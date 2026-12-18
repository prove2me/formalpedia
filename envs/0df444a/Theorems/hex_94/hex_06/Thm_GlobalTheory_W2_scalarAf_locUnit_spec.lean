-- Prove2me | Theorems.hex_94.hex_06.Thm_GlobalTheory_W2_scalarAf_locUnit_spec
-- name    : GlobalTheory.W2.scalarAf_locUnit_spec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T07:37:27.023422+00:00
-- url     : https://prove2.me/theorems/94062a9f-44f4-510d-95e7-6a002ac211b4
-- title:
--   W2: scalar Af loc Unit spec
-- statement:
--   The W2 construction uses the scalar Af loc Unit spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/InvMemLatMonoidOfMemAwaySupp.lean#L662-L675
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/InvMemLatMonoidOfMemAwaySupp.lean#L662-L675

import Mathlib
import Definitions.hex_13.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_EqOneOfHeckeEigNeBot
import Definitions.hex_60.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDivPlace
import Definitions.hex_8e.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMonHomIdPow
import Definitions.hex_2f.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NontrivialOfArtinQE
import Definitions.hex_ce.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibrePowerMapOfTotalSpacesIsPullback
import Definitions.hex_76.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelEqKN
import Definitions.hex_30.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HodgePullHodgePull
import Definitions.hex_97.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConjMemOfMemHeckeLevel
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_f3.hex_09.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_InvMemLatMonoidOfMemAwaySupp
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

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
open GlobalTheory GlobalTheory.W2
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.HodgeCoh
open GlobalTheory.LKTrip GlobalTheory.LKGeo GlobalTheory.HeckeCorr
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {G : HTGroup p}
variable (L : Link D G)

theorem GlobalTheory.W2.scalarAf_locUnit_spec {S : Finset ℕ} {v : AwayP p} (hv : ∀ q ∈ S, q.Prime → (q : ℤ) ∉ v.1.asIdeal)
    {x : (v.1.adicCompletion ℚ)ˣ} (hx : (x : v.1.adicCompletion ℚ) ∈ v.1.adicCompletionIntegers ℚ)
    (hx' : ((x⁻¹ : (v.1.adicCompletion ℚ)ˣ) : v.1.adicCompletion ℚ) ∉ v.1.adicCompletionIntegers ℚ) (N : ℕ) :
    scalarAf G (locUnit v x) ∈ awayGrp G S ∧ scalarAf G (locUnit v x) ∈ latMonoid L ∧
      scalarAf G (locUnit v x) ∉ L.KN N := by sorry
