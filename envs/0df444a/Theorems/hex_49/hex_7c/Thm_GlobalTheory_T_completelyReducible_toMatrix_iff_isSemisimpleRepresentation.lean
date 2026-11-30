-- Prove2me | Theorems.hex_49.hex_7c.Thm_GlobalTheory_T_completelyReducible_toMatrix_iff_isSemisimpleRepresentation
-- name    : GlobalTheory.T.completelyReducible_toMatrix_iff_isSemisimpleRepresentation
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:39:32.378875+00:00
-- url     : https://prove2.me/theorems/497cd7d6-4f9c-41aa-8429-361060422e89
-- title:
--   T: completely Reducible to Matrix iff is Semisimple Representation
-- statement:
--   The T construction uses the completely Reducible to Matrix iff is Semisimple Representation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/CompletelyReducibleToMatrixIffIsSemisimpleRepresStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/CompletelyReducibleToMatrixIffIsSemisimpleRepresStatement.lean#L7-L8

import Mathlib
import Definitions.hex_b9.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CompletelyReducibleToMatrixIffIsSemisimpleRepres
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_f9.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CompletelyReducibleToMatrixIffIsSemisimpleRepresStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.completelyReducible_toMatrix_iff_isSemisimpleRepresentation : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (G : Type) [Group G] (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (b : Module.Basis ι ℂ V), SS (Set.range fun g => LinearMap.toMatrix b b (ρ g)) ↔ ρ.IsSemisimpleRepresentation := by sorry
