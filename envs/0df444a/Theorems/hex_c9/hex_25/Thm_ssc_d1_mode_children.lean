-- Prove2me | Theorems.hex_c9.hex_25.Thm_ssc_d1_mode_children
-- name    : ssc_d1_mode_children
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:25.044957+00:00
-- url     : https://prove2.me/theorems/c925eec4-d684-5b5c-98ba-cb557ea7f6e3
-- title:
--   The parent evaluation factors into products of independent child contractions
-- statement:
--   Expand each target group's row polynomial in its incoming modes. For a fixed choice of exponents, the row coefficient depends only on the target's bits, and each substituted linear form depends only on its source group's bits. Summing the bits independently within each group yields the product of child values.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Section D.4.6, factorization by group. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_c5.hex_25.Def_SscModes

theorem ssc_d1_mode_children {R : Type} [CommSemiring R] {r : ℕ} {b : Fin r → ℕ}
    {m : Fin r → Fin r → ℕ} (P : Ssc.D1.Rows (R := R) b m) (L : Ssc.D1.SourceForms (R := R) b m) :
    Ssc.D1.groupsValue P L =
      Finset.univ.sum (fun β : Ssc.D1.Tuple P => Finset.univ.prod (Ssc.D1.childValue P L β)) := by sorry
