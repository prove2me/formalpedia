-- Prove2me | Theorems.hex_9a.hex_b9.Thm_GlobalTheory_Ex_IntVal_exists_radius
-- name    : GlobalTheory.Ex.IntVal.exists_radius
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:05:43.816704+00:00
-- url     : https://prove2.me/theorems/9ab9e81a-81f3-5d58-bc1c-ddc09cc6d3db
-- title:
--   Int Val: exists radius
-- statement:
--   The Int Val construction uses the exists radius property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/DegenerationValuesIntOfAdmissibleBase.lean#L66-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/DegenerationValuesIntOfAdmissibleBase.lean#L66-L88

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_65.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBimultiplicativeOfSecondQuotConst
import Definitions.hex_f9.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationValuesIntOfAdmissibleBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.IntVal

theorem GlobalTheory.Ex.IntVal.exists_radius {C S : Type} [NormedField C] [IsUltrametricDist C] [CommRing S] (f : S →+* C) (hf : ∀ x, ‖f x‖ ≤ 1)
    (I : Ideal S) (hI : I.FG) (h : ∀ x ∈ I, ‖f x‖ < 1) :
    ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ ∀ n : ℕ, ∀ x ∈ I ^ n, ‖f x‖ ≤ t ^ n := by sorry
