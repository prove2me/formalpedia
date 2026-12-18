-- Prove2me | Theorems.hex_61.hex_5b.Thm_PluralismPairwise_Main_lemma_C_1
-- name    : PluralismPairwise.Main.lemma_C_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:42:34.545418+00:00
-- url     : https://prove2.me/theorems/615bc45e-7d20-5a2e-842b-05a4cdc30366
-- title:
--   Lemma C.1 — weight recovery implies a 2ε-optimal rule
-- statement:
--   For $d$ normalized utilities, any candidate rule class, and arbitrary real weight vectors $\hat\omega,\omega^*$ with $\ell_1$ distance at most $\varepsilon$, if $\hat F$ and $F^*$ maximize their respective weighted utilities on the class, then $U_{\omega^*}(\hat F)\ge U_{\omega^*}(F^*)-2\varepsilon$.
--
--   Differences from the source:
--   - generalization: the surrounding simulation setting uses simplex weights → Lean allows arbitrary real weight vectors; reason: the shift-and-distance proof uses only the $\ell_1$ bound, so every source instance specializes
-- source:
--   arXiv:2607.02672v2, Lemma C.1, p. 53 (PDF 54)

import Definitions.hex_2a.hex_a6.Def_PluralismPairwise_Main_Core

namespace PluralismPairwise.Main

/-- arXiv:2607.02672v2, Lemma C.1, p. 53 (PDF 54). -/
theorem lemma_C_1 {d : ℕ} {R : Type*} (u : Fin d → R → ℝ)
    (hnorm : ∀ j F G, |u j F - u j G| ≤ 1) (S : Set R)
    (what wstar : Fin d → ℝ) (epsilon : ℝ)
    (hclose : ∑ j, |what j - wstar j| ≤ epsilon) (Fhat Fstar : R)
    (hhat : Fhat ∈ argMaxOn S (fun F => ∑ j, what j * u j F))
    (hstar : Fstar ∈ argMaxOn S (fun F => ∑ j, wstar j * u j F)) :
    (∑ j, wstar j * u j Fhat) ≥ (∑ j, wstar j * u j Fstar) - 2 * epsilon := by sorry

end PluralismPairwise.Main
