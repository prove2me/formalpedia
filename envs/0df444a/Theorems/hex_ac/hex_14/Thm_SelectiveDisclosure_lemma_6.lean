-- Prove2me | Theorems.hex_ac.hex_14.Thm_SelectiveDisclosure_lemma_6
-- name    : SelectiveDisclosure.lemma_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:35:59.385143+00:00
-- url     : https://prove2.me/theorems/ac149a4a-ad2e-509e-876e-77173e9556cb
-- title:
--   Lemma 6 — in the setting of Appendix G.1 some index i satisfies u_i ≥ u*_i ≥ u_{i+1}
-- statement:
--   In the setting of Appendix G.1 (as in Lemma 5): there is an index $i$ with $u_i\ge u^*_i\ge u_{i+1}$; such an $i$ lies in $\{1,\dots,k-1\}$.
--
--   Differences from the source:
--   - reading: Lemma 6 inside Appendix G.1, with "full disclosure is suboptimal at π" → IsG1Setup k πv u uS (as in Lemma 5); reason: without u* > Σ_j π_j u_j the lemma fails: k = 2, π = (1/2, 1/2), u = (2, 0), u* = 1/2 gives u*_1 = −1 < u₂ = 0
--   - generalization: ∃ i ∈ {1, 2, …, k} → ∃ i with 1 ≤ i and i + 1 ≤ k; reason: at i = k the printed condition involves u_{k+1}, which is undefined, and u_k ≥ u*_k = +∞ is false; a witness in {1, …, k − 1} is a witness in {1, …, k}
--   - encoding: u*_k = +∞ → ustar = ⊤ : EReal at i ≥ k; reason: as in Lemma 5
-- source:
--   Dai, Fudenberg and Pei, Bayesian Persuasion with Selective Disclosure, arXiv:2601.05914v1, Lemma 6, p. 33 (PDF 34)

import Mathlib
import Definitions.hex_7a.hex_4f.Def_SelectiveDisclosure_ustar

namespace SelectiveDisclosure

/-- **Lemma 6** (arXiv:2601.05914v1, Lemma 6, p. 33, PDF 34), in the setting of Appendix G.1 with
`u*_k = +∞`: there is an index `i` with `u_i ≥ u*_i ≥ u_{i+1}`; it lies in `{1, …, k − 1}`. -/
theorem lemma_6 (k : ℕ) (πv u : ℕ → ℝ) (uS : ℝ) (hG : IsG1Setup k πv u uS) :
    ∃ i, 1 ≤ i ∧ i + 1 ≤ k ∧
      (u i : EReal) ≥ ustar k πv u uS i ∧ ustar k πv u uS i ≥ (u (i + 1) : EReal) := by sorry

end SelectiveDisclosure
