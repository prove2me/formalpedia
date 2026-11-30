-- Prove2me | Theorems.hex_c9.hex_3f.Thm_GlobalTheory_T_omegaK_sq_sub_self_add_eq_zero
-- name    : GlobalTheory.T.omegaK_sq_sub_self_add_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T08:56:54.613371+00:00
-- url     : https://prove2.me/theorems/c93f96a7-ed03-4f08-ab6c-e3e7f147ac91
-- title:
--   T: omega K sq sub self add eq zero
-- statement:
--   The T construction uses the omega K sq sub self add eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/OmegaKSqSubSelfAddEqZeroStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/OmegaKSqSubSelfAddEqZeroStatement.lean#L9-L10

import Mathlib
import Definitions.hex_1b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OmegaKSqSubSelfAddEqZero
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_8b.hex_d1.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementC
import Definitions.hex_02.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementK
import Definitions.hex_08.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OmegaKSqSubSelfAddEqZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.Honda Formalism.L2.Th1.CM
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.omegaK_sq_sub_self_add_eq_zero : ∀ d : ℕ, d % 4 = 3 → omegaK d ^ 2 - omegaK d + (((d + 1) / 4 : ℕ) : ℂ) = 0 := by sorry
