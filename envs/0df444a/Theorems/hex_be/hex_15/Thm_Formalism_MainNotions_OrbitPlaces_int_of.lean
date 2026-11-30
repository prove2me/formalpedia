-- Prove2me | Theorems.hex_be.hex_15.Thm_Formalism_MainNotions_OrbitPlaces_int_of
-- name    : Formalism.MainNotions.OrbitPlaces.int_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:32:59.712135+00:00
-- url     : https://prove2.me/theorems/be15c9b2-f6a8-5775-9dbe-2435f6f740ae
-- title:
--   Orbit Places: int of
-- statement:
--   The Orbit Places construction uses the int of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/OrbitPlaces.lean#L934-L944
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/OrbitPlaces.lean#L934-L944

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

theorem Formalism.MainNotions.OrbitPlaces.int_of {E : Ent D} {Dx : DivX D} {T : TwForms D} {sp : ℝ} (hk : KForm E Dx T sp) (hi : JetIntegralityBis E Dx) :
    LiftIntegrality D Dx T sp := by sorry
