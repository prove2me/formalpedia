-- Prove2me | Theorems.hex_7c.hex_18.Thm_ssc_d1_coded_children
-- name    : ssc_d1_coded_children
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:36.437902+00:00
-- url     : https://prove2.me/theorems/7c18bd9a-2364-5a41-86e7-426706345f1e
-- title:
--   The recursive identity over all bounded weighted codes
-- statement:
--   The child-contraction identity sums over all positive-weight exponent codes below the precision budget, regardless of the supports of the tensor entries. Every unsupported code has an identically zero child.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Appendix D.4.6, recursion identity over all feasible tuples. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_61.hex_d2.Def_SscModeCodes

theorem ssc_d1_coded_children {R : Type} [CommSemiring R] {r : ℕ} {b : Fin r → ℕ} {m : Fin r → Fin r → ℕ}
    (P : Ssc.D1.Rows (R := R) b m) (L : Ssc.D1.SourceForms (R := R) b m)
    (w : ∀ t s, Fin (m t s) → ℕ) (positive : ∀ t s z, 0 < w t s z)
    (p : ℕ) (precision : (2:R)^p = 0) :
    Ssc.D1.groupsValue P (fun t s z v => (2:R)^(w t s z)*L t s z v) =
      (Finset.univ.filter (fun code : Ssc.D1.ModeCode m p => Ssc.D1.codeWeight w code < p)).sum
        (fun code => (2:R)^(Ssc.D1.codeWeight w code) * Finset.univ.prod (Ssc.D1.codedChild P L code)) := by sorry
