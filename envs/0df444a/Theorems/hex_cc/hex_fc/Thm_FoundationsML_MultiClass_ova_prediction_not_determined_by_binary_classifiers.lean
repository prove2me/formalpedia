-- Prove2me | Theorems.hex_cc.hex_fc.Thm_FoundationsML_MultiClass_ova_prediction_not_determined_by_binary_classifiers
-- name    : FoundationsML.MultiClass.ova_prediction_not_determined_by_binary_classifiers
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T07:59:42.933067+00:00
-- url     : https://prove2.me/theorems/ccfce471-3e69-4911-84b1-c40e6efd69a9
-- title:
--   OVA calibration problem: binary classifiers and normalized magnitudes do not determine the OVA prediction
-- statement:
--   This is the calibration problem of the one-versus-all technique (Section 9.4.1).
--
--   The OVA hypothesis predicts $h(x)=\arg\max_{l}f_l(x)$ from scoring functions $f_l$, each trained independently with binary classifier $h_l=\mathrm{sgn}(f_l)$. The theorem states that the OVA prediction is not determined by the binary classifiers $h_l$, even after normalizing every scoring function to uniform magnitude.
--
--   There exist two families of scoring functions $f=(f_0,f_1)$ and $g=(g_0,g_1)$ on a two-point input space $\mathcal X=\{x_0,x_1\}$, with two classes, such that:
--
--   1. they induce the same binary classifiers: $\mathrm{sgn}(f_l(x))=\mathrm{sgn}(g_l(x))$ for all $l$ and $x$;
--   2. both families are normalized to uniform magnitude: $\max_{x}|f_l(x)|=\max_x|g_l(x)|=1$ for each class $l$;
--   3. the OVA predictions differ at $x_0$: $f_0(x_0)>f_1(x_0)$, so OVA with $f$ predicts class $0$, while $g_1(x_0)>g_0(x_0)$, so OVA with $g$ predicts class $1$.
--
--   This formalizes the remark that the scores of independently learned functions $f_l$ are in general not comparable. The OVA rule (9.16) "admits no principled justification", and "this problem cannot be corrected by simply normalizing the scores of each function to make their magnitudes uniform".
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), Section 9.4.1 (one-versus-all), discussion of the calibration problem after (9.16), p. 229

import Mathlib

namespace FoundationsML.MultiClass

theorem ova_prediction_not_determined_by_binary_classifiers :
    ∃ (f g : Fin 2 → Fin 2 → ℝ),
      (∀ l x, Real.sign (f l x) = Real.sign (g l x)) ∧
      (∀ l, (∀ x, |f l x| ≤ 1) ∧ (∃ x, |f l x| = 1)) ∧
      (∀ l, (∀ x, |g l x| ≤ 1) ∧ (∃ x, |g l x| = 1)) ∧
      ∃ x, (∀ l, l ≠ 0 → f l x < f 0 x) ∧ (∀ l, l ≠ 1 → g l x < g 1 x) := by sorry

end FoundationsML.MultiClass
