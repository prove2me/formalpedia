-- Prove2me | Theorems.hex_65.hex_c1.Thm_SumProduct_card_construction_floor
-- name    : SumProduct.card_construction_floor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-23T01:04:32.256211+00:00
-- url     : https://prove2.me/theorems/65c1ec3d-4526-471d-8164-8104d74e1c79
-- title:
--   Sum Product: card construction floor
-- statement:
--   The Lemma 4.1 construction `A = B^×(Y)·(⌊X⌋ + B⁺(εX))` has exactly `|B^×(Y)|·|B⁺(εX)|`
--   elements, for `X ≥ 2` and `0 < ε ≤ 3/20` (instantiating [`card_construction`] via the floor-ratio
--   bound).
--
--   Source: https://github.com/mathlib-initiative/sum_product/blob/80e4127a67742659d521466204c6d2d7e0ca2b3f/SumProduct/Construction.lean#L180-L190
-- source:
--   https://github.com/mathlib-initiative/sum_product/blob/80e4127a67742659d521466204c6d2d7e0ca2b3f/SumProduct/Construction.lean#L180-L190

import Definitions.hex_d6.hex_bd.Def_SumProduct_Boxes
import Definitions.hex_e1.hex_b5.Def_SumProduct_GoldenRatio
import Definitions.hex_65.hex_0c.Def_SumProduct_UnitSeparation
import Definitions.hex_2f.hex_af.Def_SumProduct_Martinet
import Definitions.hex_0b.hex_ee.Def_SumProduct_AdditiveCount
import Definitions.hex_99.hex_51.Def_SumProduct_MultiplicativeCount
import Definitions.hex_e6.hex_ca.Def_SumProduct_RegulatorBound
import Definitions.hex_f7.hex_c7.Def_SumProduct_Construction
set_option autoImplicit true
open scoped NumberField
open Pointwise
open SumProduct
open scoped Classical

theorem SumProduct.card_construction_floor (K : Type*) [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    (Y : ℝ) {X ε : ℝ} (hX : 2 ≤ X) (hε0 : 0 < ε) (hε : ε ≤ 3 / 20) :
    ((boxMult K Y ×ˢ boxAdd K (ε * X)).image
        (fun gb : (𝓞 K)ˣ × 𝓞 K => (gb.1 : 𝓞 K) * ((⌊X⌋₊ : 𝓞 K) + gb.2))).card
      = (boxMult K Y).card * (boxAdd K (ε * X)).card := by sorry
