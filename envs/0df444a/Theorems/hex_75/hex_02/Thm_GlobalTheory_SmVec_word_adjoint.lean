-- Prove2me | Theorems.hex_75.hex_02.Thm_GlobalTheory_SmVec_word_adjoint
-- name    : GlobalTheory.SmVec.word_adjoint
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T07:58:43.199243+00:00
-- url     : https://prove2.me/theorems/7502344f-22bc-52db-a70e-54c09d2062f4
-- title:
--   Sm Vec: word adjoint
-- statement:
--   The Sm Vec construction uses the word adjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqZeroOfInnerSmooth.lean#L228-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqZeroOfInnerSmooth.lean#L228-L238

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_ff.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothVecLowKSub
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_13.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfInnerSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.S Formalism.L2.Theta Formalism.QuantumDeterminants Matrix
open scoped ContDiff InnerProductSpace Topology
open GlobalTheory GlobalTheory.SmVec
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {G : Matrix (Fin n) (Fin n) ℂ} {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem GlobalTheory.SmVec.word_adjoint (hG : IsUnit G) (hπ : IsURepOn (UH G) π) {l : List (Matrix (Fin n) (Fin n) ℂ)}
    (hl : ∀ X ∈ l, X ∈ lieG G) {u : H} (hu : u ∈ smSub G π) :
    ∃ u' ∈ smSub G π, ∀ w ∈ smSub G π, ⟪u, word π l w⟫_ℂ = ⟪u', w⟫_ℂ := by sorry
