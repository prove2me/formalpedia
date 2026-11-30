-- Prove2me | Theorems.hex_d0.hex_48.Thm_GlobalTheory_SgAlg_WittField_isUn_mul
-- name    : GlobalTheory.SgAlg.WittField.isUn_mul
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T04:16:29.230645+00:00
-- url     : https://prove2.me/theorems/d048cadb-43fa-45bd-82c1-6b94f3327461
-- title:
--   Witt Field: is Un mul
-- statement:
--   The Witt Field construction uses the is Un mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/WittExtensionHermitianFrames.lean#L78-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/WittExtensionHermitianFrames.lean#L78-L83

import Mathlib
import Definitions.hex_2f.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_InFrameStabilizer
import Definitions.hex_9d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WittExtensionHermitianFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.SgAlg GlobalTheory.SgAlg.WittField
variable {E : Type} [Field E] {σ : E →+* E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}

theorem GlobalTheory.SgAlg.WittField.isUn_mul {g h : Matrix (Fin n) (Fin n) E} (hg : IsUn σ J g) (hh : IsUn σ J h) :
    IsUn σ J (g * h) := by sorry
