-- Prove2me | Theorems.hex_81.hex_d6.Thm_RenyiGapFreeGirth_proposition_6_5
-- name    : RenyiGapFreeGirth.proposition_6_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:21:44.847916+00:00
-- url     : https://prove2.me/theorems/81d608a1-bd4d-5ae0-8910-3d74553c2776
-- title:
--   Proposition 6.5 (Verification of the smaller filter $F_*$)
-- statement:
--   For (128), the filter $F_*$ of (129) is real symmetric with real algebraic entries and $0\prec F_*\preceq I_{n_*}$; for every $A\in\mathcal A_{D_*}$, $\|F_*T_{*,A}F_*\|\le C_*\|A\|_{HS}$ with $C_*=\sqrt{103/2}$, and $(D_*+1)\tau_{n_*}(I_{n_*}-F_*^2)<\delta_*=2^{-40}$ (130). In particular $\Phi_*$ is a channel with real algebraic entries.
--
--   Differences from the source:
--   - encoding: σ_d through the basis (114) of A_D → uniform measure on the unit sphere of ℝ^{ordered pairs s≠t}, mapped by A_st = ((x_st+x_ts)+i(x_st−x_ts))/2; reason: another orthonormal basis of A_D; the uniform measure on the HS sphere does not depend on the basis
--   - encoding: channel = completely positive trace-preserving linear map → IsLinearMap, positive semidefinite Choi matrix, trace preserving; reason: Choi criterion for complete positivity in finite dimensions
--   - encoding: Tr ρ² and τ_n of complex matrices (real numbers) → real part of the complex trace; reason: the traces are real; the real part is the value
--   - encoding: matrix indices fixed by the lexicographic orders of S, W, legs and vertices → index types Fin r → S and legs → V_ℓ without an order; reason: no conclusion depends on the order of an orthonormal basis
--   - encoding: a channel "with real algebraic entries" → HasRealAlgEntries: every Choi coefficient [Φ(E_ij)]_st has zero imaginary part and real part algebraic over ℚ; reason: these coefficients are the entries of the channel in the fixed matrix-unit bases
-- source:
--   Zhen, Chen, Wang, Closed-Form Arbitrary-Gap Rényi Nonadditivity Above Any Positive Order via Direct Products of Free Groups and High-Girth Graphs, arXiv:2610.06533v1, Proposition 6.5, p. 34

import Mathlib
import Definitions.hex_45.hex_a3.Def_RenyiGapFreeGirth_Quantum
import Definitions.hex_a7.hex_be.Def_RenyiGapFreeGirth_Filter

open Matrix
open scoped ComplexOrder

namespace RenyiGapFreeGirth

/-- **Proposition 6.5 (Verification of the smaller filter)**, arXiv:2610.06533v1, p. 34.
For (128), the filter `F_*` of (129) is real symmetric with real algebraic entries and
`0 ≺ F_* ⪯ I_{n_*}`; for every `A ∈ A_{D_*}`, `‖F_* T_{*,A} F_*‖ ≤ C_*‖A‖_HS`, and
`(D_* + 1)τ_{n_*}(I_{n_*} − F_*²) < δ_*` (130). In particular `Φ_*` is a channel with real algebraic
entries. -/
theorem proposition_6_5 :
    (∀ i j, IsRealAlg (Fstar i j)) ∧ Fstarᵀ = Fstar ∧ Fstar.PosDef ∧ (1 - Fstar).PosSemidef ∧
    (∀ A : Matrix (Br 64 2 1) (Br 64 2 1) ℂ, InAD A →
        opNorm (Fstar * testT (WVN mstar) A * Fstar) ≤ Cstar * hsNorm A) ∧
    ((Dstar : ℝ) + 1) * (ntr (1 - Fstar * Fstar)).re < deltaStar ∧
    IsChannel PhiStar ∧ HasRealAlgEntries PhiStar := by sorry

end RenyiGapFreeGirth
