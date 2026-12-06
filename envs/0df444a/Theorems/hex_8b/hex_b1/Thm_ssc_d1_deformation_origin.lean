-- Prove2me | Theorems.hex_8b.hex_b1.Thm_ssc_d1_deformation_origin
-- name    : ssc_d1_deformation_origin
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:19.811399+00:00
-- url     : https://prove2.me/theorems/8bb11695-e7b0-56da-b290-ce22b06e9a37
-- title:
--   The deformed network at the identity equals the original contraction
-- statement:
--   For row and column entry products on independent Boolean wire assignments over a commutative ring, the multilinear selectors at the identity matrix vanish unless the two assignments coincide. Summing leaves exactly the ordinary contraction, including the zero-wire case.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Section D.4.3, deformed contraction at the origin. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_3c.hex_0b.Def_SscDeformation

theorem ssc_d1_deformation_origin {R : Type} [CommRing R] {n : ℕ} (A B : (Fin n → Bool) → R) :
    Ssc.D1.deformation A B (fun i j => if i = j then 1 else 0) =
      Finset.univ.sum (fun x => A x * B x) := by sorry
