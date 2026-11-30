-- Prove2me | Theorems.hex_6d.hex_7f.Thm_GlobalTheory_LeviOnly_isPsh_of_leviEq
-- name    : GlobalTheory.LeviOnly.isPsh_of_leviEq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:34:28.235127+00:00
-- url     : https://prove2.me/theorems/6d7fd6f7-e1f4-54d1-9157-951188d49739
-- title:
--   Levi Only: is Psh of levi Eq
-- statement:
--   The Levi Only construction uses the is Psh of levi Eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MIntEqOfLeviEq.lean#L67-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MIntEqOfLeviEq.lean#L67-L71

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

theorem GlobalTheory.LeviOnly.isPsh_of_leviEq {P Q : LocPot X} (hQ : IsPotential A Q)
    (h : ∀ j, ∀ y ∈ (A.chart j).target, ∀ w, leviAt A P j y w = leviAt A Q j y w) (hp : IsPsh A P) : IsPsh A Q := by sorry
