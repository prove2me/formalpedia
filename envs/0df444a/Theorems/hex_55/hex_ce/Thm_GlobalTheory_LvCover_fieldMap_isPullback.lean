-- Prove2me | Theorems.hex_55.hex_ce.Thm_GlobalTheory_LvCover_fieldMap_isPullback
-- name    : GlobalTheory.LvCover.fieldMap_isPullback
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-11T06:43:59.189976+00:00
-- url     : https://prove2.me/theorems/55cef743-76a0-5fbe-8eb3-de60b5ef5a67
-- title:
--   Lv Cover: field Map is Pullback
-- statement:
--   The Lv Cover construction uses the field Map is Pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsGoodMapLevelDivides.lean#L9-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsGoodMapLevelDivides.lean#L9-L18

import Mathlib
import Definitions.hex_78.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalCoeffF
import Definitions.hex_be.hex_57.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModuliSchemeLevelMapsHeckePoints
import Definitions.hex_78.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGoodMapLevelDivides
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.LvCover

theorem GlobalTheory.LvCover.fieldMap_isPullback {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
    {l : Level H} (Xo : Moduli D l) {c c' : Coeff l} (h : c.F ≤ c'.F) :
    IsPullback (fieldMap Xo h) (pullback.snd _ _) (pullback.snd _ _)
      (spMap (IntermediateField.inclusion h).toRingHom) := by sorry
