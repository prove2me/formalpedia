-- Prove2me | Theorems.hex_b2.hex_d1.Thm_GlobalTheory_OrthFrames_exists_perm_initial
-- name    : GlobalTheory.OrthFrames.exists_perm_initial
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T19:35:00.162501+00:00
-- url     : https://prove2.me/theorems/b2d1c9dc-44fa-5143-9252-ad1002b487f0
-- title:
--   Orth Frames: exists perm initial
-- statement:
--   The Orth Frames construction uses the exists perm initial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramMatrixOfMassFrameDiagonal.lean#L13-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramMatrixOfMassFrameDiagonal.lean#L13-L48

import Mathlib
import Definitions.hex_8a.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsRestFurther
import Definitions.hex_36.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramMatrixOfMassFrameDiagonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.FWT GlobalTheory.CovTop
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.OrthFrames
open Matrix
open scoped ComplexConjugate

theorem GlobalTheory.OrthFrames.exists_perm_initial {r : ℕ} (P : Fin r → Prop) [DecidablePred P] :
    ∃ (σ : Equiv.Perm (Fin r)) (p : ℕ), ∀ a, P (σ a) ↔ (a : ℕ) < p := by sorry
