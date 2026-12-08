-- Prove2me | Theorems.hex_b1.hex_1b.Thm_FebitNonlocal_lemma_F_5
-- name    : FebitNonlocal.lemma_F_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:13:16.999292+00:00
-- url     : https://prove2.me/theorems/b11bea45-4c0e-5e61-99a5-8eb6022fa27e
-- title:
--   Lemma F.5 — $\mathcal X_i=\frac{X+iY}2\otimes T_i+\frac{X-iY}2\otimes T_i^\dagger$ on $H^{\rm cond}_i$ with $T_i$ unitary from $J^c_{iL}\otimes J^c_{iR}$ onto $J^a_{iL}\otimes J^a_{iR}$
-- statement:
--   **Setting of Section F.** A fixed loop $1\to2\to\cdots\to N\to1$ of $N\ge3$ parties, phases $\varphi$ with $\sum_i\varphi_i\equiv\phi_l\pmod{2\pi}$, $\phi_l\in\{0,\pi\}$; an untrusted strategy in the partially self-tested form of [SBB23] on spaces $(S_{iR}\otimes J_{iR})\otimes(S_{iL}\otimes J_{iL})$, $S\cong\mathbb C^2$: sources $|\hat\psi_i\rangle=(|01\rangle_{S_{iL}S_{(i+1)R}}|\zeta^c_i\rangle+|10\rangle|\zeta^a_i\rangle)/\sqrt2$ (F.3) with unit junk states, projective measurements whose coarse-grained elements are $\hat\Pi^0=|00\rangle\langle00|\otimes1$, $\hat\Pi^2=|11\rangle\langle11|\otimes1$, $\hat\Pi^{1_+}+\hat\Pi^{1_-}=(|01\rangle\langle01|+|10\rangle\langle10|)\otimes1$ for every input (F.4), and reproducing the trusted distribution of Theorem B.2 (sources (B.15), measurements (B.7) with (B.17) for party $1$, (B.18) for the others). $\mathcal X_i,\mathcal Z_i$ are (F.14), $H^{\rm cond}_i$ is (F.21) with the junk supports (F.22).
--
--   **Statement.** For every party $i$ there is a unitary $T_i$ from $J^c_{iL}\otimes J^c_{iR}$ onto $J^a_{iL}\otimes J^a_{iR}$ such that $\mathcal X_i|_{H^{\rm cond}_i}=\big(\tfrac{X+iY}2\otimes T_i+\tfrac{X-iY}2\otimes T_i^\dagger\big)|_{H^{\rm cond}_i}$ (F.25), $X=|10\rangle\langle01|+|01\rangle\langle10|$, $Y=i|10\rangle\langle01|-i|01\rangle\langle10|$ on $S_{iR}S_{iL}$.
--
--   Differences from the source:
--   - reading: Lemma stated inside the proof of Theorem B.2 with its hypotheses implicit ("the conditional subspace", the [SBB23] form, the trusted probabilities used in Supplemental Material K) → explicit hypotheses: N ≥ 3, phases Σ φ ≡ ϕ_l, ϕ_l ∈ {0, π}, and `P.SectionFSetting φ` (unit junk states, PVMs, sources (F.3) and coarse-grained measurements (F.4) on the image spaces ℂ² ⊗ J, reproduction of the trusted distribution of Theorem B.2); reason: the paper's Section F context (pp. 30-34); "up to local isometries" in (F.3) is absorbed by writing the strategy on the image spaces; nothing is added
--   - encoding: a unitary T_i between the closed subspaces J^c_{iL} ⊗ J^c_{iR} and J^a_{iL} ⊗ J^a_{iR}, and its adjoint → a pair (T, Tinv) of bounded operators on ℓ²(J_{iL} × J_{iR}) such that T maps J^c ⊗ J^c isometrically onto J^a ⊗ J^a with inverse Tinv (`UnitaryBetween`); T† = Tinv on J^a ⊗ J^a; reason: only the restrictions to these subspaces enter; any unitary between them extends (by 0 on the orthogonal complement) to such a pair
--   - encoding: complex Hilbert spaces H (C^{d} or separable infinite-dimensional), Hilbert tensor products H ⊗ H′, operators O ⊗ 1 → ℓ²(ι) = `L2 ι` for an index type ι (an orthonormal basis), ℓ²(ι) ⊗̂ ℓ²(κ) = ℓ²(ι × κ); O ⊗ 1, A ⊗ B applied slice by slice (`liftAt`, `applyParties`, `tensorApply`, `toL2`); reason: every complex Hilbert space is isometric to ℓ²(ι) for an orthonormal basis indexed by ι, and the isometry carries tensor products and local operators to these; same instances
--   - encoding: parties A, B, C (or 1, …, N) and sources α, β, γ; wirings l ∈ {ABC, ACB, AB, AC, BC}; party-based labels i_R (received half), i_L (own half) → 0-based indices Fin N (A, B, C = 0, 1, 2; party 1 = index 0); a wiring is a permutation σ, party i receiving the half L of source σ i (`wABC` = A←γ, B←α, C←β, …, `loopPerm N` = the loop 1→2→⋯→N→1); reason: a relabelling; the five wirings are the five non-identity permutations (p. 17)
--   - encoding: phase equations Σ φ = ϕ_l → ∃ k : ℤ, Σ φ = ϕ_l + 2πk; reason: phases enter only through e^{iφ}; equality modulo 2π is the meaning of the phase equations
-- source:
--   arXiv:2606.12363v1, Lemma F.5, p. 35

import Mathlib
import Definitions.hex_7c.hex_a2.Def_FebitNonlocal_Basic
import Definitions.hex_26.hex_dd.Def_FebitNonlocal_Game
import Definitions.hex_3c.hex_0f.Def_FebitNonlocal_SelfTest

universe u

namespace FebitNonlocal

/-- **Lemma F.5** (arXiv:2606.12363v1, p. 35). In the setting of Section F (see Lemma F.3), for
every party `i` there is a unitary `Tᵢ` from `J^c_{iL} ⊗ J^c_{iR}` onto `J^a_{iL} ⊗ J^a_{iR}` with
`𝒳ᵢ|_{H^cond_i} = ((X + iY)/2 ⊗ Tᵢ + (X − iY)/2 ⊗ Tᵢ†)|_{H^cond_i}` (F.25),
`X = |10⟩⟨01| + |01⟩⟨10|`, `Y = i|10⟩⟨01| − i|01⟩⟨10|` on `S_{iR}S_{iL}`. -/
theorem lemma_F_5 (N : ℕ) (hN : 3 ≤ N) (φ : Fin N → ℝ) (ϕ : ℝ) (hϕ : ϕ = 0 ∨ ϕ = Real.pi)
    (hsum : ∃ k : ℤ, ∑ i, φ i = ϕ + 2 * Real.pi * k)
    (P : PartialFormStrategy.{u} N) (hP : P.SectionFSetting φ) :
    ∀ i, ∃ T Tinv : L2 (P.JO i × P.JS (loopPerm N i)) →L[ℂ] L2 (P.JO i × P.JS (loopPerm N i)),
      P.IsXDecomp i T Tinv := by sorry

end FebitNonlocal
