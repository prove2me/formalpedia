-- Prove2me | Theorems.hex_98.hex_84.Thm_GlobalTheory_T_conductorRoot_sub_one_length_le_tameValue
-- name    : GlobalTheory.T.conductorRoot_sub_one_length_le_tameValue
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:27:33.281902+00:00
-- url     : https://prove2.me/theorems/98842dc4-7bd8-57cd-8bd3-40fc2d47ed3f
-- title:
--   T: conductor Root sub one length le tame Value
-- statement:
--   The T construction uses the conductor Root sub one length le tame Value property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConductorRootSubOneLengthLeTameValueStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConductorRootSubOneLengthLeTameValueStatement.lean#L7-L8

import Mathlib
import Definitions.hex_c7.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConductorRootSubOneLengthLeTameValue
import Definitions.hex_27.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CommutingEndomorphismCondition
import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_20.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConductorRootSubOneLengthLeTameValueStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.conductorRoot_sub_one_length_le_tameValue : ∀ (D : D7) (C : NChoice D), NChTie D C → ∀ i : D.nd.Loc, ∀ v ∈ D.nd.Q i, ((lenUnit (O := D.nd.O i) (D.nd.l i) (D.nd.O i ⧸ Ideal.span {D.nd.zeta i v - 1}) : ℚ) : ℝ) ≤ BlochKatoReduction.Gen.tameVal (D.ntw.l (C.twI (D.nd.w i))) (KillingConditions.psiW C (D.nd.w i)) (D.nd.plOm.1 v) := by sorry
