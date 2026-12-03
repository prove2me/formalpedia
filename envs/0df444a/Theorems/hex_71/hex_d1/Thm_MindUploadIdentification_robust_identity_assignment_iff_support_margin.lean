-- Prove2me | Theorems.hex_71.hex_d1.Thm_MindUploadIdentification_robust_identity_assignment_iff_support_margin
-- name    : MindUploadIdentification.robust_identity_assignment_iff_support_margin
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T03:33:11.512154+00:00
-- url     : https://prove2.me/theorems/71d1a5ff-2c91-5689-88ba-593ab19edb0d
-- title:
--   When bounded identification-score errors preserve the unique best assignment
-- statement:
--   Consider the identification score matrix $S$, where $S_{ij}$ is the score of model $i$ on target $j$. Use a complete equally weighted matrix and compare the identity to admissible permutations $\pi$, such as permutations within strata. For $n\ge 2$, the own-minus-all-others mean statistic in the validation protocol ranks these permutations in the same order as $Q_S(\pi)=\sum_j S_{\pi(j),j}$, since the latter is multiplied by a positive factor and an assignment-independent offset is added.
--
--   Let $m(\pi)=\#\{j:\pi(j)\ne j\}$. For a fixed $\varepsilon\ge 0$, prove that the identity strictly beats every admissible nonidentity permutation for every error matrix satisfying $|E_{ij}|\le\varepsilon$ exactly when every such competitor satisfies
--   $$Q_S(\operatorname{id})-Q_S(\pi)>2\varepsilon m(\pi).$$
--
--   This is the closed-error-box, strict-winner criterion. In an exhaustive test that includes the observed assignment and counts ties in the upper tail, it certifies when the observed minimum $p=1/K$ persists. It does not certify null exchangeability, power, or the completeness of an empirical score matrix.
-- source:
--   Mind Uploading validation protocol, Step 6, score matrix, exhaustive ranks and tie rule, https://mind-upload.com/validation.html#protocol ; assignment stability reference: M. P. Friedlander (2026), Smoothed analysis of stability radii for the assignment problem, §2.2 Lemma 2.1, https://arxiv.org/html/2611.01584v1 . This is a bounded-error specialization for an admissible competitor set, not a new optimization result.

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
open scoped BigOperators

namespace MindUploadIdentification
theorem robust_identity_assignment_iff_support_margin
    (n : Nat) (S : Fin n → Fin n → ℝ) (ε : ℝ) (he : 0 ≤ ε)
    (admissible : (Fin n → Fin n) → Prop) :
    (∀ E : Fin n → Fin n → ℝ, (∀ i j, |E i j| ≤ ε) →
      ∀ π : Fin n → Fin n, Function.Bijective π → admissible π → π ≠ id →
        0 < ∑ j, ((S j j + E j j) - (S (π j) j + E (π j) j))) ↔
    (∀ π : Fin n → Fin n, Function.Bijective π → admissible π → π ≠ id →
      2 * ε * ((Finset.univ.filter (fun j => π j ≠ j)).card : ℝ) <
        ∑ j, (S j j - S (π j) j)) := by sorry
end MindUploadIdentification
