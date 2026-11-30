-- Prove2me | Theorems.hex_d8.hex_eb.Thm_GlobalTheory_locDens_eq_of_eq_add_const_on
-- name    : GlobalTheory.locDens_eq_of_eq_add_const_on
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:33:23.710143+00:00
-- url     : https://prove2.me/theorems/d8eb3318-fdb2-4fb1-8f79-c585704fb1db
-- title:
--   Global Theory: loc Dens eq of eq add const on
-- statement:
--   The Global Theory construction uses the loc Dens eq of eq add const on property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MongeAmpereExhaustionLimit.lean#L9-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MongeAmpereExhaustionLimit.lean#L9-L32

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_46.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MongeAmpereExhaustionLimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
open scoped ENNReal
open GlobalTheory

theorem GlobalTheory.locDens_eq_of_eq_add_const_on {n : ℕ} {Y : Type} [TopologicalSpace Y]
    (B : FinHolAtlas n Y) (Φ Φ' : LocPot Y) (j : Fin B.n)
    (T : Set Y) (hT : IsOpen T) (c : ℝ) (hc : ∀ x, ∀ y ∈ T, Φ.φ x y = Φ'.φ x y + c)
    (w : Fin n → ℂ) (hw : w ∈ (B.chart j).target ∩ (B.chart j).symm ⁻¹' T) :
    locDens B (fun _ => Φ) j w = locDens B (fun _ => Φ') j w := by sorry
