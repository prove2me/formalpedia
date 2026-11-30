-- Prove2me | Theorems.hex_b6.hex_18.Thm_Formalism_MainNotions_OrbitPlaces_kform_of_ker
-- name    : Formalism.MainNotions.OrbitPlaces.kform_of_ker
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:56:22.589051+00:00
-- url     : https://prove2.me/theorems/b618b791-1268-5927-a4ff-20ab0cdfa79e
-- title:
--   Orbit Places: kform of ker
-- statement:
--   The Orbit Places construction uses the kform of ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/OrbitPlaces.lean#L1621-L1656
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/OrbitPlaces.lean#L1621-L1656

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
variable {Dx : DivX D} {T : TwForms D}

theorem Formalism.MainNotions.OrbitPlaces.kform_of_ker (E : KerEnt D Dx T) (Ee : Ent D) (hν : ∀ u i, Ee.nu u i = nuD D u i) (hTh : Ee.Th = E.Th)
    (hSB : SB E) (hU : E.UnUnit) (hR : KmapRat E) (hK : KFi D T) {sp : ℝ} (hsp : SupSpansPsiPart D sp) : KForm Ee Dx T sp := by sorry
