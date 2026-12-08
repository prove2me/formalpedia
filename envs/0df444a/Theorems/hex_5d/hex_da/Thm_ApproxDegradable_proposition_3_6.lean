-- Prove2me | Theorems.hex_5d.hex_da.Thm_ApproxDegradable_proposition_3_6
-- name    : ApproxDegradable.proposition_3_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:36:23.442702+00:00
-- url     : https://prove2.me/theorems/5dda8f79-b376-5629-8d14-10fb4acd7008
-- title:
--   Proposition 3.6: $\varepsilon_\Phi$ (20) is the value of the semidefinite program (24)
-- statement:
--   The optimization problem (20) can be expressed as a semidefinite program: for every channel $\Phi:S(A)\to S(B)$ with Stinespring dilation (environment $E$),
--   (a) the map $X\mapsto J(\Xi_X\circ\Phi)$ ($\Xi_X$ the map with Choi operator $X$) is $\mathbb C$-linear, and
--   (b) (Eq. (24) with $\|Y\|_\infty=\inf\{\mu:Y\le\mu1\}$, footnote 2)
--   $$\varepsilon_\Phi=2\inf\Big\{\mu\in\mathbb R:\ \exists Z\in S(E\otimes A),\,X\in S(E\otimes B),\ Z\ge J(\Phi^c)-J(\Xi_X\circ\Phi),\ Z\ge0,\ X\ge0,\ \operatorname{tr}_EX=1_B,\ \operatorname{tr}_EZ\le\mu1_A\Big\},$$
--   a linear objective under linear matrix inequalities and linear equations in $(\mu,Z,X)$, where $\varepsilon_\Phi=\inf_\Xi\|\Phi^c-\Xi\circ\Phi\|_\diamond$ over channels $\Xi:S(B)\to S(E)$ (20). $J$ is the unnormalized Choi operator of p. 3.
--
--   Differences from the source:
--   - encoding: a channel Φ : S(A) → S(B) with a Stinespring isometry V : A → B ⊗ E, complementary channel Φc(ρ) = tr_B VρV†, |E| = dim E → a Kraus family N : QChannel a b (environment E indexed by N.ι, |E| = card N.ι), Φc = complChannel N (Kraus operators (L_j)_{k,x} = (K_k)_{j,x}); reason: a Kraus family {K_k} is the same datum as the isometry V = Σ_k K_k ⊗ |k⟩_E, and every isometry V : A → B ⊗ E arises this way (K_k = (1 ⊗ ⟨k|)V)
--   - encoding: ‖Θ‖⋄ = max_{ρ ∈ D(A⊗A)} ‖(Θ ⊗ I_A)(ρ)‖tr (unhalved) → WildeQIT.diamondNorm, the supremum over all reference dimensions n and density operators on R_n ⊗ A of the trace norm (unhalved); reason: for a difference of channels a reference of dimension |A| attains the supremum, so the two values coincide; both are unhalved
--   - encoding: quantum systems are (nonzero) finite-dimensional Hilbert spaces → [Nonempty a] for the input index type; reason: excludes only the zero-dimensional input space, on which there is no state and the infimum is degenerate (junk value 0)
--   - reading: "The optimization problem (20) can be expressed as a semidefinite program" → the identity ε_Φ = 2·(optimal value of (24)), with ‖tr_E Z‖∞ replaced by its SDP form of footnote 2, together with the ℂ-linearity of X ↦ J(Ξ_X ∘ Φ); reason: this is what the proof establishes ((21)-(24), "since the Choi-Jamiołkowski representation is linear"); the efficiency of SDP solvers is quoted from [19] and is not a statement of the paper
--   - encoding: the variable J(Ξ) with J(Ξ) ≥ 0, tr_E J(Ξ) = 1_B, and the term J(Ξ ∘ Φ) → a matrix variable X on E ⊗ B with X ≥ 0, tr_E X = 1_B, and choiComp Φ X = J(Ξ_X ∘ Φ); reason: by p. 3 these constraints characterize the Choi operators of channels Ξ : B → E, and Ξ_{J(Ξ)} = Ξ
--   - encoding: inf in (20) over cptp Ξ, and inf in (24) → real infimum ⨅ over Kraus channels (epsDeg) and real sInf over the feasible values μ; reason: both sets are nonempty and bounded below by 0 for a nonempty input, so the real infima are the infima
-- source:
--   D. Sutter, V. B. Scholz, A. Winter, R. Renner, Approximate Degradable Quantum Channels, arXiv:1412.0980v3, Proposition 3.6, p. 10 (PDF 10)

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_93.hex_a5.Def_WildeQIT_diamondNorm
import Definitions.hex_06.hex_80.Def_ZeroCapacityChannels_Basics
import Definitions.hex_23.hex_a8.Def_ZeroCapacityChannels_coherentInfo
import Definitions.hex_2f.hex_e5.Def_ZeroCapacityChannels_privateInfo
import Definitions.hex_37.hex_64.Def_ApproxDegradable_binEnt
import Definitions.hex_fd.hex_e2.Def_ApproxDegradable_Channels
import Definitions.hex_ca.hex_0b.Def_ApproxDegradable_Choi
import Definitions.hex_f5.hex_5b.Def_ApproxDegradable_Degradable
import Definitions.hex_16.hex_03.Def_ApproxDegradable_epsParams

open Matrix WildeQIT ZeroCapacityChannels
open scoped ComplexOrder

namespace ApproxDegradable

open Classical in
/-- **Proposition 3.6**, arXiv:1412.0980v3, p. 10: the optimization problem (20) can be expressed
as a semidefinite program. Formalized as the program (24): (a) `X ↦ J(Ξ_X ∘ Φ)` is `ℂ`-linear,
and (b) `ε_Φ = 2 inf { μ : Z ≥ J(Φc) − J(Ξ_X ∘ Φ), Z ≥ 0, X ≥ 0, tr_E X = 1_B, tr_E Z ≤ μ 1_A }`
(with `‖tr_E Z‖∞ = inf {μ : tr_E Z ≤ μ 1}`, footnote 2), over `Z ∈ S(E ⊗ A)`, `X = J(Ξ) ∈ S(E ⊗ B)`,
`μ ∈ ℝ`: a linear objective under linear matrix inequalities and linear equations. -/
theorem proposition_3_6 {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    [Nonempty a] (N : QChannel a b) :
    IsLinearMap ℂ (choiComp (e := N.ι) N) ∧
    epsDeg N = 2 * sInf {μ : ℝ | ∃ (Z : Matrix (N.ι × a) (N.ι × a) ℂ)
        (X : Matrix (N.ι × b) (N.ι × b) ℂ),
        (Z - (choi (complChannel N) - choiComp N X)).PosSemidef ∧ Z.PosSemidef ∧
        X.PosSemidef ∧ ptraceLeft X = 1 ∧ ((μ : ℂ) • (1 : Matrix a a ℂ) - ptraceLeft Z).PosSemidef} := by sorry

end ApproxDegradable
