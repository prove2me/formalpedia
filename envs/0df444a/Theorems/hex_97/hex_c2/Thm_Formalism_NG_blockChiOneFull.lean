-- Prove2me | Theorems.hex_97.hex_c2.Thm_Formalism_NG_blockChiOneFull
-- name    : Formalism.NG.blockChiOneFull
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T10:17:46.488612+00:00
-- url     : https://prove2.me/theorems/97c24da5-11b1-498c-b467-81b9b6f1f30c
-- title:
--   NG: block Chi One Full
-- statement:
--   The NG construction uses the block Chi One Full property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/CharacterColumnKernels/IdempotentNormalForms/BlockChiOneFullOf.lean#L135-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/CharacterColumnKernels/IdempotentNormalForms/BlockChiOneFullOf.lean#L135-L135

import Definitions.hex_02.hex_92.Def_Formalism_CharacterColumnKernels_CharacterColumnKernelEqualityForm
import Definitions.hex_76.hex_20.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_BlockRhoFull
import Definitions.hex_54.hex_b9.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_LengthKerSmulLe
import Definitions.hex_e9.hex_2d.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_BlockChiOneTriv
import Definitions.hex_15.hex_39.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_ColKerChiOne
import Definitions.hex_5e.hex_1e.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_BlockChiOneFullOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.NG
universe u₁ u₂ u₃ u₄ u₅ u₆

theorem Formalism.NG.blockChiOneFull : StatBlockChiOneFull := by sorry
