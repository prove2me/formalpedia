-- Prove2me | Theorems.hex_ac.hex_db.Thm_FranklKupavskii2022_EMC_layer_family_bound
-- name    : FranklKupavskii2022.EMC.layer_family_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:04:02.623962+00:00
-- url     : https://prove2.me/theorems/acdb8618-bf1c-51ce-bb31-d40a3a38dfb9
-- title:
--   Upper bound $|\mathcal G|\le 0.399\,s\binom{m}{k-1}$ for initial families with small shadow matching number
-- statement:
--   There is $s_0$ such that for all $s\ge s_0$, all $k\ge2$ and all integers $m$ with $1.666\,s(k-1)-1\le m\le\frac53 s(k-1)$ the following holds. Let $\mathcal G\subseteq\binom{[m]}k$ be an initial family with $\nu(\partial\mathcal G)\le s$ and
--   $$|\partial\mathcal G|\le\binom m{k-1}-\binom{m-s}{k-1}.$$
--   Then
--   $$|\mathcal G|\le 0.399\,s\binom m{k-1}.$$
--
--   The hypothesis on $|\partial\mathcal G|$ is the Erdős Matching Conjecture for $(k-1)$-uniform families on $m$ points (the induction hypothesis in the proof of Theorem 14). Since $0.399<\frac{c-1}{c}$ for $c=1.666$, the conclusion applied to $\mathcal G=\mathcal F(\emptyset)$ gives condition (27) of Lemma 16; this is the content of Lemma 17, here proved for every $k\ge2$ (including $k=2,3$).
--
--   **Formalization Note.** $\partial\mathcal G$ is Mathlib's shadow; the binomial difference is taken in $\mathbb R$.
-- source:
--   Frankl–Kupavskii, The Erdős Matching Conjecture and concentration inequalities, arXiv:1806.08855v3, Appendix §10 (proof of Lemma 17, pp. 23–27), uniform in k ≥ 2

import Mathlib
import Definitions.hex_04.hex_dc.Def_FranklKupavskii2022_EMC_matchingNumber
import Definitions.hex_4a.hex_47.Def_FranklKupavskii2022_EMC_IsInitial
open FinsetFamily

namespace FranklKupavskii2022.EMC

theorem layer_family_bound :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ∀ k : ℕ, 2 ≤ k → ∀ m : ℕ,
      (1666 / 1000 : ℝ) * s * ((k : ℝ) - 1) - 1 ≤ m → (m : ℝ) ≤ 5 / 3 * s * ((k : ℝ) - 1) →
      ∀ G : Finset (Finset ℕ), G ⊆ (Finset.Icc 1 m).powersetCard k → IsInitial m k G →
      matchingNumber (∂ G) ≤ s →
      ((∂ G).card : ℝ) ≤ (m.choose (k - 1) : ℝ) - ((m - s).choose (k - 1) : ℝ) →
      (G.card : ℝ) ≤ 399 / 1000 * s * (m.choose (k - 1) : ℝ) := by sorry

end FranklKupavskii2022.EMC
