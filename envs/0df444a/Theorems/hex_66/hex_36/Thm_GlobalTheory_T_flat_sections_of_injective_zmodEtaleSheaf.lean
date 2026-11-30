-- Prove2me | Theorems.hex_66.hex_36.Thm_GlobalTheory_T_flat_sections_of_injective_zmodEtaleSheaf
-- name    : GlobalTheory.T.flat_sections_of_injective_zmodEtaleSheaf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:29:11.555195+00:00
-- url     : https://prove2.me/theorems/66368131-0578-5821-8c24-408db92569b5
-- title:
--   T: flat sections of injective zmod Etale Sheaf
-- statement:
--   The T construction uses the flat sections of injective zmod Etale Sheaf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatSectionsOfInjectiveZmodEtaleSheafStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatSectionsOfInjectiveZmodEtaleSheafStatement.lean#L7-L8

import Mathlib
import Definitions.hex_df.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatSectionsOfInjectiveZmodEtaleSheaf
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_95.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatSectionsOfInjectiveZmodEtaleSheafStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.flat_sections_of_injective_zmodEtaleSheaf : ∀ (q : ℕ) [NeZero q] (M : Shv (ZMod q)) [Injective M], (∀ U : Scheme.{0}, Module.Flat (ULift.{1} (ZMod q)) (Sec M U)) ∧ FlatS M := by sorry
