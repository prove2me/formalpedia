-- Prove2me | Theorems.hex_b8.hex_b6.Thm_GlobalTheory_Doubling_hasSignature_iff
-- name    : GlobalTheory.Doubling.hasSignature_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:52:03.507304+00:00
-- url     : https://prove2.me/theorems/b8b64acf-dd2c-5622-8016-a5fca2e8b11e
-- title:
--   Doubling: has Signature iff
-- statement:
--   The Doubling construction uses the has Signature iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsGLSubmatrix.lean#L137-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsGLSubmatrix.lean#L137-L155

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_f0.hex_76.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemSiegelOfIffRightAct
import Definitions.hex_71.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsGLSubmatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Doubling
open NumberField Matrix Formalism.BasicNotions Formalism.UG GlobalTheory.AdelicU
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem GlobalTheory.Doubling.hasSignature_iff {n : Type} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ} {p q : ℕ} : HasSignature J p q ↔
    ∃ (e : Fin p ⊕ Fin q ≃ n) (P : GL n ℂ), cT (starRingEnd ℂ) P.1 * J * P.1 = blkMat e 1 (-1) := by sorry
