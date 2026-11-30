-- Prove2me | Theorems.hex_bf.hex_47.Thm_Formalism_MainNotions_OrbitPlaces_sum_orbBC
-- name    : Formalism.MainNotions.OrbitPlaces.sum_orbBC
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T08:33:15.682715+00:00
-- url     : https://prove2.me/theorems/bf47906e-ad52-4435-98e6-1b35208252ac
-- title:
--   Orbit Places: sum orb BC
-- statement:
--   The Orbit Places construction uses the sum orb BC property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/OrbitPlaces.lean#L1212-L1224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/OrbitPlaces.lean#L1212-L1224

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

theorem Formalism.MainNotions.OrbitPlaces.sum_orbBC (p : ℕ) (f : Pl D → ℝ) (R : Finset (Pl D)) (hR : IsReps D p R) :
    ∑ r ∈ R.filter (fun r => r ∉ kindA D p), ∑ s : ZMod (nP D p), f (orbMap D p r s) = ∑ z ∈ kindBC D p, f z := by sorry
