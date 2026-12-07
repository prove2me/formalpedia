-- Prove2me | Theorems.hex_53.hex_b3.Thm_UpperTheory_countable_functionField_finiteType
-- name    : UpperTheory.countable_functionField_finiteType
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T18:42:05.466618+00:00
-- url     : https://prove2.me/theorems/53b34a39-f7fb-532f-b3ae-da518ad9852b
-- title:
--   Upper Theory: countable function Field finite Type
-- statement:
--   The Upper Theory construction uses the countable function Field finite Type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/CountableFunctionFieldFiniteType.lean#L8-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/CountableFunctionFieldFiniteType.lean#L8-L33

import Mathlib
import Definitions.hex_93.hex_da.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ValCount
import Definitions.hex_55.hex_71.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsValuationSubringDominatingSubring
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_18.hex_6c.Def_Development_AutomorphicArithmetic_DivisorFrames_CountableFunctionFieldFiniteType
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry IsLocalRing GlobalTheory GlobalTheory.ValCount GlobalTheory.TrueGeo
open scoped Classical

theorem UpperTheory.countable_functionField_finiteType :
    ∀ (R : Type) [CommRing R] [Countable R] (X : Scheme.{0}) [IsIntegral X] (p : X ⟶ Spec (.of R)) [LocallyOfFiniteType p], Countable X.functionField := by sorry
