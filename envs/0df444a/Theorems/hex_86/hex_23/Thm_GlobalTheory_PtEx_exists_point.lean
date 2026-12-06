-- Prove2me | Theorems.hex_86.hex_23.Thm_GlobalTheory_PtEx_exists_point
-- name    : GlobalTheory.PtEx.exists_point
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T23:22:34.919723+00:00
-- url     : https://prove2.me/theorems/8623d76b-c01c-547e-ae86-2161d4609c81
-- title:
--   Pt Ex: exists point
-- statement:
--   The Pt Ex construction uses the exists point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetNeZeroOfSignature.lean#L83-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetNeZeroOfSignature.lean#L83-L98

import Mathlib
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Definitions.hex_81.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsColReduced
import Definitions.hex_6e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetNeZeroOfSignature
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.IntTerm
open GlobalTheory GlobalTheory.PtEx

theorem GlobalTheory.PtEx.exists_point {K : Type} [Zero K] {n : ℕ} (w : Equiv.Perm (Fin n)) (d : Fin n → K) (hd : ∀ a, d a ≠ 0)
    (hC : ∀ a b, a < b → (w a : ℕ) = w b + 1 → (b : ℕ) = a + 1 ∧ d a = d b) :
    ∃ p : Formalism.MainNotions.S.Point K n, Formalism.MainNotions.S.ptMat p = Matrix.of fun a b => if a = w b then d b else 0 := by sorry
