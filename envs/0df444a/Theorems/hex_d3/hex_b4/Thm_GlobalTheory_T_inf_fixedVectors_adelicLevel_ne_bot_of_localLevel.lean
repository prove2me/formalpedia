-- Prove2me | Theorems.hex_d3.hex_b4.Thm_GlobalTheory_T_inf_fixedVectors_adelicLevel_ne_bot_of_localLevel
-- name    : GlobalTheory.T.inf_fixedVectors_adelicLevel_ne_bot_of_localLevel
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:35:14.183936+00:00
-- url     : https://prove2.me/theorems/d3b49383-5ae1-5e42-bf6d-0b88f981001f
-- title:
--   T: inf fixed Vectors adelic Level ne bot of local Level
-- statement:
--   The T construction uses the inf fixed Vectors adelic Level ne bot of local Level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InfFixedVectorsAdelicLevelNeBotOfLocalLevelStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InfFixedVectorsAdelicLevelNeBotOfLocalLevelStatement.lean#L8-L9

import Mathlib
import Definitions.hex_9b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfFixedVectorsAdelicLevelNeBotOfLocalLevel
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_b3.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfFixedVectorsAdelicLevelNeBotOfLocalLevelStatement
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.inf_fixedVectors_adelicLevel_ne_bot_of_localLevel : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (S : Set (Pl E)), IsSection S → ∀ (K' : ∀ w : Pl E, Subgroup (UL n w)), IsLevelFam (fun w : Pl E => MonoidHom.id (UL n w)) (KL n) K' → ∀ π : Submodule ℂ (UA E n → ℂ), IsAutRepU π → HasLevel S π K' → π ⊓ fixed (RF E n) (globLev S K') ≠ ⊥ := by sorry
