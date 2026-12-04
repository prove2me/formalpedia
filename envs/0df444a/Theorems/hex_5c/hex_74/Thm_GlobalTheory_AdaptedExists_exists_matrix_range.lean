-- Prove2me | Theorems.hex_5c.hex_74.Thm_GlobalTheory_AdaptedExists_exists_matrix_range
-- name    : GlobalTheory.AdaptedExists.exists_matrix_range
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T10:20:47.964163+00:00
-- url     : https://prove2.me/theorems/5c74bafc-e47e-5518-b13b-1b2c65fc8b06
-- title:
--   Adapted Exists: exists matrix range
-- statement:
--   The Adapted Exists construction uses the exists matrix range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HasSignatureComplement.lean#L131-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HasSignatureComplement.lean#L131-L137

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameOfHasSignature
import Definitions.hex_87.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasSignatureComplement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.AutInhab
open GlobalTheory GlobalTheory.AdaptedExists
variable {E : Type} [Field E] {n : ℕ}

theorem GlobalTheory.AdaptedExists.exists_matrix_range {k : Type} [Fintype k] [DecidableEq k] (U : Submodule E (Fin n → E))
    (hU : Module.finrank E U = Fintype.card k) :
    ∃ T : Matrix (Fin n) k E, Function.Injective T.mulVecLin ∧ LinearMap.range T.mulVecLin = U := by sorry
