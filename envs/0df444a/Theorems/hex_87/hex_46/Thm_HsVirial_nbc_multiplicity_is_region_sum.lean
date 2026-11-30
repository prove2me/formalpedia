-- Prove2me | Theorems.hex_87.hex_46.Thm_HsVirial_nbc_multiplicity_is_region_sum
-- name    : HsVirial.nbc_multiplicity_is_region_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:36:54.16214+00:00
-- url     : https://prove2.me/theorems/87463858-e142-57c1-ac36-9d28a3d59e46
-- title:
--   Hs Virial: nbc multiplicity is region sum
-- statement:
--   The Hs Virial construction uses the nbc multiplicity is region sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCVolume.lean#L166-L172
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCVolume.lean#L166-L172

import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Definitions.hex_44.hex_59.Def_NBCVolume
set_option autoImplicit true
open HsVirial

theorem HsVirial.nbc_multiplicity_is_region_sum {X T : Type}
    (points : List X) (trees : List T) (weight : X -> Nat)
    (region : T -> X -> Bool) :
    sumNat (points.map (fun x =>
      weight x * nbcMultiplicity trees region x)) =
      sumNat (trees.map (nbcRegionWeight points weight region)) := by sorry
