-- Prove2me | Theorems.hex_b1.hex_fc.Thm_GlobalTheory_LKGeo_GammaUniq_eq_zero_of_dvd_laHat
-- name    : GlobalTheory.LKGeo.GammaUniq.eq_zero_of_dvd_laHat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:29:30.681057+00:00
-- url     : https://prove2.me/theorems/b1fc0fa6-8567-5cc3-a753-8edd08a82bef
-- title:
--   Gamma Uniq: eq zero of dvd la Hat
-- statement:
--   The Gamma Uniq construction uses the eq zero of dvd la Hat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramFiberMeasuresChangeOfForm.lean#L179-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramFiberMeasuresChangeOfForm.lean#L179-L187

import Mathlib
import Definitions.hex_6f.hex_f0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Classify
import Definitions.hex_44.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSimSys
import Definitions.hex_c1.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudeActionAdelicLatticeStatement
import Definitions.hex_b3.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EndIsogenyAlgebraInjectiveClearDenom
import Definitions.hex_15.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitOnInjectiveOfCommRing
import Definitions.hex_52.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramFiberMeasuresChangeOfForm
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField Matrix IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.DiscreteGroups.LocalClassField
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.PDivGroup GlobalTheory.Dieu GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKGeo
open GlobalTheory.UPel.HT.TateCompare
open scoped TensorProduct
open scoped Classical
open GlobalTheory GlobalTheory.LKGeo GlobalTheory.LKGeo.GammaUniq
variable {p : ℕ} [Fact p.Prime] {D : Datum p}

theorem GlobalTheory.LKGeo.GammaUniq.eq_zero_of_dvd_laHat (z : AfP p ⊗[ℚ] VQ D)
    (h : ∀ n : ℕ, 0 < n → n.Coprime p → ∃ w ∈ LaHat D, z = n • w) : z = 0 := by sorry
