-- Prove2me | Theorems.hex_a5.hex_0d.Thm_GaussConstCopies_theorem_6_4
-- name    : GaussConstCopies.theorem_6_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:00:08.403561+00:00
-- url     : https://prove2.me/theorems/a50d988b-6cad-5ae3-8bce-517478e04033
-- title:
--   Theorem 6.4 — zero-mean bosonic robustness: $p_0(\psi)\ge1-\tau\Rightarrow\exists\phi\in G^0_m$, $F_{G^0_m}(\psi)^2\ge|\langle\phi|\psi\rangle|^2\ge1-8\tau$
-- statement:
--   For every number of bosonic modes $m$, every pure state $\psi\in P(H_m)$ and every real $\tau$: if the two-copy test $P_0=\mathrm{proj}\ker\Lambda$ accepts with probability $p_0(\psi)\ge1-\tau$, then there is a zero-mean Gaussian state $\phi\in G^0_m$ with
--   $$F_{G^0_m}(\psi)^2\ \ge\ |\langle\phi|\psi\rangle|^2\ \ge\ 1-8\tau .$$
--
--   Differences from the source:
--   - encoding: bosonic H_m = L²(ℝ^m) ≅ F_∨(ℂ^m) → Fock model ℓ²(ℕ^m), ladder operators acting on coefficient functions; reason: the Hermite-basis unitary of p. 12; nothing is truncated
--   - encoding: G⁰_m = {ψ ∝ U_S|0⟩} → Gb0 m: unit ψ with Σ_k (S_jk + i S_{m+j,k}) R_k ψ = 0 for all j, some S ∈ Sp(2m); reason: U_S†|0⟩ is the ray annihilated by U_S† a_j U_S = Σ_k (S_jk + i S_{m+j,k}) R_k/√2 (p. 12: U_S† R U_S = S R)
--   - encoding: ker Λ for the closed operator Λ (domain: graph-norm closure of finite Fock combinations, p. 13) → kerLamB m = {Ψ ∈ ℓ²(ℕ^m × ℕ^m) : ΛΨ = 0 coefficientwise}; reason: Λ preserves total particle number; its closure is the direct sum of the finite sector blocks with maximal domain, whose kernel is exactly this set
--   - encoding: pure states ψ ∈ P(H) → unit vectors ψ (‖ψ‖ = 1); reason: every quantity in the statement is invariant under a global phase, so it depends only on the ray
-- source:
--   Briët, Castro-Silva, Walter, Witteveen, arXiv:2610.06794v2, Theorem 6.4, p. 15

import Definitions.hex_23.hex_f5.Def_GaussConstCopies_Boson
import Definitions.hex_9f.hex_da.Def_GaussConstCopies_TwoCopyTest

namespace GaussConstCopies

/-- **Theorem 6.4** (arXiv:2610.06794v2, Theorem 6.4, p. 15). For every number of bosonic modes
`m`, every pure state `ψ ∈ P(H_m)` and every `τ`: if `p₀(ψ) ≥ 1 − τ`, there is a zero-mean Gaussian
state `ϕ ∈ G⁰_m` with `F_{G⁰_m}(ψ)² ≥ |⟨ϕ|ψ⟩|² ≥ 1 − 8τ`. -/
theorem theorem_6_4 (m : ℕ) (ψ : FockB m) (hψ : ‖ψ‖ = 1) (τ : ℝ)
    (h : 1 - τ ≤ pAcc (P0 m) ψ) :
    ∃ ϕ ∈ Gb0 m,
      ‖inner ℂ ϕ ψ‖ ^ 2 ≤ fid (Gb0 m) ψ ^ 2 ∧ 1 - 8 * τ ≤ ‖inner ℂ ϕ ψ‖ ^ 2 := by sorry

end GaussConstCopies
