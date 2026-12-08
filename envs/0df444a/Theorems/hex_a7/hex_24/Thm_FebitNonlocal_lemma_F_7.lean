-- Prove2me | Theorems.hex_a7.hex_24.Thm_FebitNonlocal_lemma_F_7
-- name    : FebitNonlocal.lemma_F_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:14:02.398477+00:00
-- url     : https://prove2.me/theorems/a724c40d-3e36-5b9c-8bcb-e9ba75175115
-- title:
--   Lemma F.7 — each $T_i$ factorizes on $|\zeta^c_{i-1}\rangle|\zeta^c_i\rangle$ as $T^{(L)}_i\otimes T^{(R)}_i$ with unitaries on the junk supports
-- statement:
--   **Setting of Section F.** A fixed loop $1\to2\to\cdots\to N\to1$ of $N\ge3$ parties, phases $\varphi$ with $\sum_i\varphi_i\equiv\phi_l\pmod{2\pi}$, $\phi_l\in\{0,\pi\}$; an untrusted strategy in the partially self-tested form of [SBB23] on spaces $(S_{iR}\otimes J_{iR})\otimes(S_{iL}\otimes J_{iL})$, $S\cong\mathbb C^2$: sources $|\hat\psi_i\rangle=(|01\rangle_{S_{iL}S_{(i+1)R}}|\zeta^c_i\rangle+|10\rangle|\zeta^a_i\rangle)/\sqrt2$ (F.3) with unit junk states, projective measurements whose coarse-grained elements are $\hat\Pi^0=|00\rangle\langle00|\otimes1$, $\hat\Pi^2=|11\rangle\langle11|\otimes1$, $\hat\Pi^{1_+}+\hat\Pi^{1_-}=(|01\rangle\langle01|+|10\rangle\langle10|)\otimes1$ for every input (F.4), and reproducing the trusted distribution of Theorem B.2 (sources (B.15), measurements (B.7) with (B.17) for party $1$, (B.18) for the others). $\mathcal X_i,\mathcal Z_i$ are (F.14), $H^{\rm cond}_i$ is (F.21) with the junk supports (F.22).
--
--   **Statement.** For any unitaries $T_i:J^c_{iL}\otimes J^c_{iR}\to J^a_{iL}\otimes J^a_{iR}$ as in Lemma F.5 (one for every party) and every $i$, there are unitary operators $T^{(L)}_i:J^c_{iL}\to J^a_{iL}$ and $T^{(R)}_i:J^c_{iR}\to J^a_{iR}$ with $T_i|\zeta^c_{i-1}\rangle|\zeta^c_i\rangle=(T^{(L)}_i\otimes T^{(R)}_i)|\zeta^c_{i-1}\rangle|\zeta^c_i\rangle$ (F.27) ($T_i$ acting on the factors $J_{iR}$ of $\zeta^c_{i-1}$ and $J_{iL}$ of $\zeta^c_i$).
--
--   Differences from the source:
--   - reading: Lemma stated inside the proof of Theorem B.2 with its hypotheses implicit ("the conditional subspace", the [SBB23] form, the trusted probabilities used in Supplemental Material K) → explicit hypotheses: N ≥ 3, phases Σ φ ≡ ϕ_l, ϕ_l ∈ {0, π}, and `P.SectionFSetting φ` (unit junk states, PVMs, sources (F.3) and coarse-grained measurements (F.4) on the image spaces ℂ² ⊗ J, reproduction of the trusted distribution of Theorem B.2); reason: the paper's Section F context (pp. 30-34); "up to local isometries" in (F.3) is absorbed by writing the strategy on the image spaces; nothing is added
--   - encoding: unitaries T^{(L)}_i : J^c_{iL} → J^a_{iL}, T^{(R)}_i : J^c_{iR} → J^a_{iR} between closed subspaces → pairs of bounded operators with `UnitaryBetween`; reason: only the restrictions to the supports enter
--   - encoding: complex Hilbert spaces H (C^{d} or separable infinite-dimensional), Hilbert tensor products H ⊗ H′, operators O ⊗ 1 → ℓ²(ι) = `L2 ι` for an index type ι (an orthonormal basis), ℓ²(ι) ⊗̂ ℓ²(κ) = ℓ²(ι × κ); O ⊗ 1, A ⊗ B applied slice by slice (`liftAt`, `applyParties`, `tensorApply`, `toL2`); reason: every complex Hilbert space is isometric to ℓ²(ι) for an orthonormal basis indexed by ι, and the isometry carries tensor products and local operators to these; same instances
--   - encoding: parties A, B, C (or 1, …, N) and sources α, β, γ; wirings l ∈ {ABC, ACB, AB, AC, BC}; party-based labels i_R (received half), i_L (own half) → 0-based indices Fin N (A, B, C = 0, 1, 2; party 1 = index 0); a wiring is a permutation σ, party i receiving the half L of source σ i (`wABC` = A←γ, B←α, C←β, …, `loopPerm N` = the loop 1→2→⋯→N→1); reason: a relabelling; the five wirings are the five non-identity permutations (p. 17)
--   - encoding: phase equations Σ φ = ϕ_l → ∃ k : ℤ, Σ φ = ϕ_l + 2πk; reason: phases enter only through e^{iφ}; equality modulo 2π is the meaning of the phase equations
-- source:
--   arXiv:2606.12363v1, Lemma F.7, p. 35

import Mathlib
import Definitions.hex_7c.hex_a2.Def_FebitNonlocal_Basic
import Definitions.hex_26.hex_dd.Def_FebitNonlocal_Game
import Definitions.hex_3c.hex_0f.Def_FebitNonlocal_SelfTest

universe u

namespace FebitNonlocal

/-- **Lemma F.7** (arXiv:2606.12363v1, p. 35). In the setting of Section F (see Lemma F.3), for
unitaries `Tᵢ` as in Lemma F.5 (for every party), each `Tᵢ` factorizes across the left and right
junk on the relevant state: there are unitaries `T^{(L)}_i : J^c_{iL} → J^a_{iL}` and
`T^{(R)}_i : J^c_{iR} → J^a_{iR}` with `Tᵢ|ζ^c_{i−1}⟩|ζ^c_i⟩ = (T^{(L)}_i ⊗ T^{(R)}_i)|ζ^c_{i−1}⟩|ζ^c_i⟩`
(F.27). -/
theorem lemma_F_7 (N : ℕ) (hN : 3 ≤ N) (φ : Fin N → ℝ) (ϕ : ℝ) (hϕ : ϕ = 0 ∨ ϕ = Real.pi)
    (hsum : ∃ k : ℤ, ∑ i, φ i = ϕ + 2 * Real.pi * k)
    (P : PartialFormStrategy.{u} N) (hP : P.SectionFSetting φ)
    (T Tinv : ∀ i, L2 (P.JO i × P.JS (loopPerm N i)) →L[ℂ] L2 (P.JO i × P.JS (loopPerm N i)))
    (hT : ∀ i, P.IsXDecomp i (T i) (Tinv i)) :
    ∀ i, ∃ (TL TLinv : L2 (P.JO i) →L[ℂ] L2 (P.JO i))
      (TR TRinv : L2 (P.JS (loopPerm N i)) →L[ℂ] L2 (P.JS (loopPerm N i))),
      UnitaryBetween TL TLinv (P.JcL i) (P.JaL i) ∧
      UnitaryBetween TR TRinv (P.JcR (loopPerm N i)) (P.JaR (loopPerm N i)) ∧
      P.midApply i (fun g => ⇑(T i (toL2 g))) (P.pairVec P.ζc i) =
        P.midApply i (tensorApply TL TR) (P.pairVec P.ζc i) := by sorry

end FebitNonlocal
