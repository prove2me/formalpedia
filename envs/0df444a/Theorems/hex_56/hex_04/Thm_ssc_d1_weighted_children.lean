-- Prove2me | Theorems.hex_56.hex_04.Thm_ssc_d1_weighted_children
-- name    : ssc_d1_weighted_children
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:25.965044+00:00
-- url     : https://prove2.me/theorems/56040290-988a-5dbe-b3a3-17f11a542fe5
-- title:
--   The grouped contraction equals the sum of child products below the precision budget
-- statement:
--   In a ring modulo a power of two, absorb the mode coefficient's dyadic factor into its source form. The parent is exactly the sum over tuples of total weight strictly below precision, with each summand the product of the independent group values times the extracted power of two. This is the algebraic recursion identity after the crossing-mode expansion.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Section D.4.6, weighted recursion identity. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_c5.hex_25.Def_SscModes

theorem ssc_d1_weighted_children {R : Type} [CommSemiring R] {r : ℕ} {b : Fin r → ℕ}
    {m : Fin r → Fin r → ℕ} (P : Ssc.D1.Rows (R := R) b m)
    (L : Ssc.D1.SourceForms (R := R) b m) (w : ∀ t s, Fin (m t s) → ℕ)
    (p : ℕ) (precision : (2:R)^p = 0) :
    Ssc.D1.groupsValue P (fun t s z v => (2:R)^(w t s z)*L t s z v) =
      (Finset.univ.filter (fun β : Ssc.D1.Tuple P => Ssc.D1.tupleWeight w β < p)).sum
        (fun β => (2:R)^(Ssc.D1.tupleWeight w β) * Finset.univ.prod (Ssc.D1.childValue P L β)) := by sorry
