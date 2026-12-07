-- Prove2me | Theorems.hex_cf.hex_a2.Thm_PositivityTheory_LocInh_map_pullHom
-- name    : PositivityTheory.LocInh.map_pullHom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:27:55.384076+00:00
-- url     : https://prove2.me/theorems/cfa2288c-9535-5192-af75-f23887fca633
-- title:
--   Loc Inh: map pull Hom
-- statement:
--   The Loc Inh construction uses the map pull Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/ExistsMapEqOfPowMul.lean#L106-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/ExistsMapEqOfPowMul.lean#L106-L109

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_09.hex_f1.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InstCommRingBcris
import Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {A : Type} [CommRing A] {a t : A}

theorem PositivityTheory.LocInh.map_pullHom {B C E : Type} [CommRing B] [Field C] [Field E] (ι : B →+* E)
    (hι : Function.Injective ι) (f : C →+* E) (hf : ∀ c, ∃ b, ι b = f c) (c : C) :
    ι (pullHom ι hι f hf c) = f c := by sorry
