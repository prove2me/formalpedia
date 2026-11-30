-- Prove2me | Theorems.hex_bf.hex_4d.Thm_GlobalTheory_T_frameStabiliser_mapsTo_completedLattice
-- name    : GlobalTheory.T.frameStabiliser_mapsTo_completedLattice
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:54:54.055153+00:00
-- url     : https://prove2.me/theorems/bf4da7e4-5d67-41f6-bcba-a9ae4ac9e87c
-- title:
--   T: frame Stabiliser maps To completed Lattice
-- statement:
--   The T construction uses the frame Stabiliser maps To completed Lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameStabiliserMapsToCompletedLatticeStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameStabiliserMapsToCompletedLatticeStatement.lean#L8-L9

import Mathlib
import Definitions.hex_c1.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameStabiliserMapsToCompletedLattice
import Mathlib
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_e1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameStabiliserMapsToCompletedLatticeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped TensorProduct Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.frameStabiliser_mapsTo_completedLattice : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ} (β : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) (Λ : Submodule (𝓞 E) (Fin n → E)), Formalism.L2.DIV.IsFrame β Λ → ∀ x ∈ Formalism.L2.DIV.St β, ∀ v ∈ Formalism.L2.Herm.hatL (F := F) Λ, x.1 *ᵥ v ∈ Formalism.L2.Herm.hatL (F := F) Λ := by sorry
