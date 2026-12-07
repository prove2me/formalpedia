-- Prove2me | Theorems.hex_cd.hex_43.Thm_GlobalTheory_T_local_operator_right_partial_pure
-- name    : GlobalTheory.T.local_operator_right_partial_pure
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:09:22.892218+00:00
-- url     : https://prove2.me/theorems/cd43de43-b2cb-5d70-8855-a366eece8f7d
-- title:
--   T: local operator right partial pure
-- statement:
--   The T construction uses the local operator right partial pure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalOperatorRightPartialPureStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalOperatorRightPartialPureStatement.lean#L12-L13

import Mathlib
import Definitions.hex_f9.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOperatorRightPartialPure
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ea.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjLinApply
import Definitions.hex_c7.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOperatorRightPartialPureStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.DblEval
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.local_operator_right_partial_pure : ∀ {F : Type} [Field F] [NumberField F] {κ κ' κ₁' : Type} [Fintype κ] [Fintype κ'] [Fintype κ₁'] (e : ((κ' → AF F) → ℂ) →ₗ[ℂ] (κ₁' → AF F) → ℂ), IsLocOp e → ∃ P : SInf F (κ ⊕ κ') →L[ℂ] SInf F (κ ⊕ κ₁'), ∀ g ∈ SB (κ ⊕ κ' → Af F), ∃ g₁ ∈ SB (κ ⊕ κ₁' → Af F), ∀ f : SInf F (κ ⊕ κ'), partR e (pureA F f g) = pureA F (P f) g₁ := by sorry
