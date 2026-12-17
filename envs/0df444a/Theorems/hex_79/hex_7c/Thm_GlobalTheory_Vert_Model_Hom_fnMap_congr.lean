-- Prove2me | Theorems.hex_79.hex_7c.Thm_GlobalTheory_Vert_Model_Hom_fnMap_congr
-- name    : GlobalTheory.Vert.Model.Hom.fnMap_congr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:35:42.054173+00:00
-- url     : https://prove2.me/theorems/797c9aef-b2a9-53c9-8a2b-a5e5411eb7c0
-- title:
--   Hom: fn Map congr
-- statement:
--   The Hom construction uses the fn Map congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ResidueFieldMapCompCongr.lean#L49-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ResidueFieldMapCompCongr.lean#L49-L54

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_4a.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsIsoGenResMapSmulHom
import Definitions.hex_91.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueFieldMapCompCongr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open GlobalTheory GlobalTheory.Vert GlobalTheory.Vert.Model
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem GlobalTheory.Vert.Model.Hom.fnMap_congr {Z Z₁ : Model O} {f f' : Hom Z₁ Z} (e : f.f = f'.f) :
    f.fnMap = f'.fnMap := by sorry
