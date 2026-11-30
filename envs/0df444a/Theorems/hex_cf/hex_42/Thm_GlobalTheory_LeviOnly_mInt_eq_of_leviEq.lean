-- Prove2me | Theorems.hex_cf.hex_42.Thm_GlobalTheory_LeviOnly_mInt_eq_of_leviEq
-- name    : GlobalTheory.LeviOnly.mInt_eq_of_leviEq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:09:34.334371+00:00
-- url     : https://prove2.me/theorems/cf425dd7-b8c5-51e8-bfde-36ef7357da21
-- title:
--   Levi Only: m Int eq of levi Eq
-- statement:
--   The Levi Only construction uses the m Int eq of levi Eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MIntEqOfLeviEq.lean#L84-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MIntEqOfLeviEq.lean#L84-L94

import Mathlib
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_c7.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MIntEqOfLeviEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4 GlobalTheory.Mean4O
noncomputable section
open GlobalTheory GlobalTheory.LeviOnly
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X}

theorem GlobalTheory.LeviOnly.mInt_eq_of_leviEq : ∀ (e : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (A : FinHolAtlas e X) (P Q : Fin e → LocPot X) (g : X → ℝ), (∀ i, IsPotential A (P i)) → (∀ i, IsPotential A (Q i)) → (∀ i, LeviEq A (P i) (Q i)) → mInt A P g = mInt A Q g ∧ ∀ i, (IsPsh A (P i) ↔ IsPsh A (Q i)) := by sorry
