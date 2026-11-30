-- Prove2me | Theorems.hex_7e.hex_41.Thm_Formalism_MainNotions_OrbitPlaces_liftI_of
-- name    : Formalism.MainNotions.OrbitPlaces.liftI_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:34:50.184132+00:00
-- url     : https://prove2.me/theorems/7e41d6c1-ff9d-5913-aad9-34fe964aff51
-- title:
--   Orbit Places: lift I of
-- statement:
--   The Orbit Places construction uses the lift I of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/OrbitPlaces.lean#L970-L1015
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/OrbitPlaces.lean#L970-L1015

import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_f2.hex_96.Def_Development_AutomorphicArithmetic_OrbitLabellings_ColDefs
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw
open Formalism Formalism.MainNotions Formalism.MainNotions.OrbitPlaces
variable {D : D7}
variable {L : SizeData₂ D}

theorem Formalism.MainNotions.OrbitPlaces.liftI_of {X : Inst D L} {K : Consts} {Dx : DivX D} {T : TwForms D} {E : Ent D} {lev : LevelData D} {Xe : ErrX D}
    {ce : ErrC} {sp : ℝ} (hk : KForm E Dx T sp) (he : EntriesAtInert E Dx X K ce) (hs : OrbitSumBound X K ce)
    (ho : OrbitParityCond D) (hb : EvenConditionsAtC E Dx) (hS : ScaledGeneratorsInSup E L K ce) :
    OneLiftInertBound D L X K Dx T lev Xe ce sp := by sorry
