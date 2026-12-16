-- Prove2me | Theorems.hex_c3.hex_ad.Thm_GlobalTheory_LKGeo_KNLevel_exists_simInv
-- name    : GlobalTheory.LKGeo.KNLevel.exists_simInv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:10:04.698349+00:00
-- url     : https://prove2.me/theorems/c3adb0ec-07d4-5ff5-837a-39da525e53e3
-- title:
--   KNLevel: exists sim Inv
-- statement:
--   The KNLevel construction uses the exists sim Inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLevelEqKN.lean#L166-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLevelEqKN.lean#L166-L180

import Mathlib
import Definitions.hex_6f.hex_f0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Classify
import Definitions.hex_e8.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_T2SpaceTensorRatFiniteAlgebraModuleTopology
import Definitions.hex_76.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelEqKN
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField Matrix IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.DiscreteGroups.LocalClassField
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.PDivGroup GlobalTheory.Dieu GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKGeo
open scoped TensorProduct
open scoped Classical
open scoped RestrictedProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LKGeo GlobalTheory.LKGeo.KNLevel
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {κ : Type} [Fintype κ] [DecidableEq κ] {G : HTGroup p}
attribute [local instance] GlobalTheory.LKGeo.KNLevel.instTopT
attribute [local instance] GlobalTheory.LKGeo.KNLevel.instModTopT
attribute [local instance] GlobalTheory.LKGeo.KNLevel.instTopRingT

theorem GlobalTheory.LKGeo.KNLevel.exists_simInv :
    ∃ mu : AfP p ⊗[ℚ] G.C → AfP p, Continuous mu ∧ ∀ s, mu (algebraMap (AfP p) (AfP p ⊗[ℚ] G.C) s) = s := by sorry
