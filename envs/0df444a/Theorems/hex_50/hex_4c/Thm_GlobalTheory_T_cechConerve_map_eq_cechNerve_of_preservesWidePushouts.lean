-- Prove2me | Theorems.hex_50.hex_4c.Thm_GlobalTheory_T_cechConerve_map_eq_cechNerve_of_preservesWidePushouts
-- name    : GlobalTheory.T.cechConerve_map_eq_cechNerve_of_preservesWidePushouts
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T10:36:48.578048+00:00
-- url     : https://prove2.me/theorems/504c73b4-b327-5baf-9484-227487fb3263
-- title:
--   T: cech Conerve map eq cech Nerve of preserves Wide Pushouts
-- statement:
--   The T construction uses the cech Conerve map eq cech Nerve of preserves Wide Pushouts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechConerveMapEqCechNerveOfPreservesWidePushoutsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechConerveMapEqCechNerveOfPreservesWidePushoutsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_90.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechConerveMapEqCechNerveOfPreservesWidePushouts
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_07.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechConerveMapEqCechNerveOfPreservesWidePushoutsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cechConerve_map_eq_cechNerve_of_preservesWidePushouts : ∀ (T : Type 1) [Category.{0} T] [HasFiniteWidePushouts T] (Ψ : T ⥤ PShᵒᵖ), (∀ n : ℕ, PreservesColimitsOfShape (WidePushoutShape (Fin (n + 1))) Ψ) → ∀ (U V : T) (g : U ⟶ V), ∃ e : ((((Arrow.mk g).cechConerve ⋙ Ψ).leftOp : Spc) ⟶ (Arrow.mk (Ψ.map g).unop).cechNerve), IsIso e ∧ e ≫ (Arrow.mk (Ψ.map g).unop).augmentedCechNerve.hom = lev Ψ (coAug g) := by sorry
