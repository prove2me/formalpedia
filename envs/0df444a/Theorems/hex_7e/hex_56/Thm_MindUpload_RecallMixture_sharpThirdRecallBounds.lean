-- Prove2me | Theorems.hex_7e.hex_56.Thm_MindUpload_RecallMixture_sharpThirdRecallBounds
-- name    : MindUpload.RecallMixture.sharpThirdRecallBounds
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-06T08:34:06.832726+00:00
-- url     : https://prove2.me/theorems/7e56e124-ee27-5aba-8a4a-ec5c99fbaccf
-- title:
--   Sharp third-delay recall bounds for mixtures with two known delay averages
-- statement:
--   ENGRAM asks what a player can infer about delayed recall from earlier measurements. Consider an idealized extension of that fictional exercise to three equally spaced delays, using separate groups with the same underlying mixture. For latent class $i$, assume a per-interval retention factor $x_i\in[0,1]$ and class weight $w_i\ge0$, where the weights sum to one. The expected recall by delay $k$ in the model is $m_k=\sum_i w_i x_i^k$. Assume the first two averages are exactly $m_1=a$ and $m_2=b$, with $0<a<1$ and $a^2\le b\le a$.
--
--   Prove that every finite mixture with those first two averages satisfies
--   $$
--   \frac{b^2}{a}\ \le\ m_3\ \le\ b-\frac{(a-b)^2}{1-a}.
--   $$
--   Show that both bounds are sharp for every such $(a,b)$: for each endpoint, there is a mixture with at most two latent classes having the prescribed $a,b$ and attaining that endpoint. Zero weights and repeated class values are allowed.
--
--   This is a finite-moment prediction problem for a specified synthetic retention model. ENGRAM motivates the question but does not assert geometric decay, equal mixture composition across groups, or exact knowledge of population recall. The result does not give an estimate for real experiments with finite-sample uncertainty.
-- source:
--   https://mind-upload.com/projects/engram/

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
open scoped BigOperators

namespace MindUpload.RecallMixture

theorem sharpThirdRecallBounds (a b : ℝ) (ha : 0 < a) (ha' : a < 1)
    (hab : a ^ 2 ≤ b) (hb : b ≤ a) :
    (∀ (n : ℕ) (w x : Fin n → ℝ),
      (∀ i, 0 ≤ w i) → (∀ i, 0 ≤ x i ∧ x i ≤ 1) →
      (∑ i, w i) = 1 → (∑ i, w i * x i) = a → (∑ i, w i * x i ^ 2) = b →
      b ^ 2 / a ≤ (∑ i, w i * x i ^ 3) ∧
      (∑ i, w i * x i ^ 3) ≤ b - (a - b) ^ 2 / (1 - a)) ∧
    (∀ c ∈ ({b ^ 2 / a, b - (a - b) ^ 2 / (1 - a)} : Set ℝ),
      ∃ w x : Fin 2 → ℝ,
        (∀ i, 0 ≤ w i) ∧ (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
        (∑ i, w i) = 1 ∧ (∑ i, w i * x i) = a ∧ (∑ i, w i * x i ^ 2) = b ∧
        (∑ i, w i * x i ^ 3) = c) := by sorry

end MindUpload.RecallMixture
