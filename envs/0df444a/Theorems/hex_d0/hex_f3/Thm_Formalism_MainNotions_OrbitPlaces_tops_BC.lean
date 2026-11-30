-- Prove2me | Theorems.hex_d0.hex_f3.Thm_Formalism_MainNotions_OrbitPlaces_tops_BC
-- name    : Formalism.MainNotions.OrbitPlaces.tops_BC
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:34:34.059057+00:00
-- url     : https://prove2.me/theorems/d0f3bfff-c1ed-5122-84a5-db7bd180c174
-- title:
--   Orbit Places: tops BC
-- statement:
--   The Orbit Places construction uses the tops BC property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/OrbitPlaces.lean#L1249-L1257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/OrbitPlaces.lean#L1249-L1257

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

theorem Formalism.MainNotions.OrbitPlaces.tops_BC (p : ℕ) (R : Finset (Pl D)) (hR : IsReps D p R) :
    ∑ r ∈ R.filter (fun r => r ∉ kindA D p), (topsOrb D p r : ℝ) = ((topsBC D p).card : ℝ) := by sorry
