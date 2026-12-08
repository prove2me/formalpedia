-- Prove2me | Theorems.hex_4f.hex_35.Thm_GlobalTheory_T_unipotentRadical_adelic_eq_rat_mul_boundedReal_mul_level
-- name    : GlobalTheory.T.unipotentRadical_adelic_eq_rat_mul_boundedReal_mul_level
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T04:27:02.059647+00:00
-- url     : https://prove2.me/theorems/4f358013-f265-5b70-a33e-053007d13a77
-- title:
--   T: unipotent Radical adelic eq rat mul bounded Real mul level
-- statement:
--   The T construction uses the unipotent Radical adelic eq rat mul bounded Real mul level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentRadicalAdelicEqRatMulBoundedRealMulLeveStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentRadicalAdelicEqRatMulBoundedRealMulLeveStatement.lean#L7-L8

import Mathlib
import Definitions.hex_47.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalAdelicEqRatMulBoundedRealMulLeve
import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_a2.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalAdelicEqRatMulBoundedRealMulLeveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unipotentRadical_adelic_eq_rat_mul_boundedReal_mul_level : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (s : ℕ) (L : Set (GL (Fin a) (Af E))), L ∈ nhds (1 : GL (Fin a) (Af E)) → ∃ R : ℝ, 0 ≤ R ∧ ∀ x : BlockIx a s → Ad E, ∃ (ξ : BlockIx a s → E) (z : BlockIx a s → Cinf E) (k : GL (Fin a) (Af E)), k ∈ L ∧ ‖z‖ ≤ R ∧ unip x = ratGL E a (unip ξ) * infGL E a (unip z) * finGL E a k := by sorry
