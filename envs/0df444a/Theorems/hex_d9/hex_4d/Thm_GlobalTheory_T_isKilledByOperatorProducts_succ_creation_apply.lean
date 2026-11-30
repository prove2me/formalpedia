-- Prove2me | Theorems.hex_d9.hex_4d.Thm_GlobalTheory_T_isKilledByOperatorProducts_succ_creation_apply
-- name    : GlobalTheory.T.isKilledByOperatorProducts_succ_creation_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:40:49.966166+00:00
-- url     : https://prove2.me/theorems/d94da00c-6e3b-5036-93d2-410924fd7fbc
-- title:
--   T: is Killed By Operator Products succ creation apply
-- statement:
--   The T construction uses the is Killed By Operator Products succ creation apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsKilledByOperatorProductsSuccCreationApplyStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsKilledByOperatorProductsSuccCreationApplyStatement.lean#L9-L10

import Mathlib
import Definitions.hex_d9.hex_82.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsKilledByOperatorProductsSuccCreationApply
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_79.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsKilledByOperatorProductsSuccCreationApplyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix GlobalTheory.FockCompare GlobalTheory.IndefiniteRowSideFullHecke.FockOrthogonalDecomposition
open scoped TensorProduct ContDiff ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isKilledByOperatorProducts_succ_creation_apply : ∀ (I M : Type) [AddCommGroup M] [Module ℂ M] (a : I → Module.End ℂ M) (c : Module.End ℂ M), (∀ i, ∃ β : ℂ, a i * c - c * a i = β • (1 : Module.End ℂ M)) → ∀ (N : ℕ) (m : M), Killed a N m → Killed a (N + 1) (c m) := by sorry
