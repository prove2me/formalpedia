-- Prove2me | Theorems.hex_4d.hex_db.Thm_GlobalTheory_LowGen_gen_iso_of_lowest_type
-- name    : GlobalTheory.LowGen.gen_iso_of_lowest_type
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:40:15.833128+00:00
-- url     : https://prove2.me/theorems/4ddb0c58-c469-5277-b583-5891e437e0e4
-- title:
--   Low Gen: gen iso of lowest type
-- statement:
--   The Low Gen construction uses the gen iso of lowest type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HighestWeightIsoOfEqualCasimir.lean#L120-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HighestWeightIsoOfEqualCasimir.lean#L120-L181

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_3d.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_KHighestEqSmulOfMinusKilled
import Definitions.hex_71.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SqrtNsqLeOfAbsLe
import Definitions.hex_7f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOrthSucc
import Definitions.hex_31.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightIsoOfEqualCasimir
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.LowGen
variable {p q : ℕ}

theorem GlobalTheory.LowGen.gen_iso_of_lowest_type : admQ7 → admQ8 → ∀ (p q : ℕ) (lam : Ix p q → ℚ), IsParam lam → GapGt lam (((p + q : ℕ) : ℝ) ^ 3 / 24 + 1) → GapGt lam (((p + q : ℕ) : ℝ) - 1) → ∀ (M M' : UGKMod p q) (u : M.M.V) (u' : M'.M.V), IsHW M.M.act (blattner lam) u → IsHW M'.M.act (blattner lam) u' → casimir M.M.act u = ((normSq lam - rhoSq (p + q) : ℚ) : ℂ) • u → casimir M'.M.act u' = ((normSq lam - rhoSq (p + q) : ℚ) : ℂ) • u' → IrrGK M'.M → (∃ e : M'.M.V →ₗ[ℂ] M.M.V, Function.Injective e ∧ (∀ Z x, e (M'.M.act Z x) = M.M.act Z (e x)) ∧ e u' = u ∧ LinearMap.range e = genSub M.M.act {u}) ∧ AdmGK M'.M := by sorry
