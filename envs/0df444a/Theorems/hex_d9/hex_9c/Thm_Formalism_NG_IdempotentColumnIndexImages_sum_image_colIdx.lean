-- Prove2me | Theorems.hex_d9.hex_9c.Thm_Formalism_NG_IdempotentColumnIndexImages_sum_image_colIdx
-- name    : Formalism.NG.IdempotentColumnIndexImages.sum_image_colIdx
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T04:56:15.492808+00:00
-- url     : https://prove2.me/theorems/d99caeef-fd8b-419b-988b-7a237acbc286
-- title:
--   Idempotent Column Index Images: sum image col Idx
-- statement:
--   The Idempotent Column Index Images construction uses the sum image col Idx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/CharacterColumnKernels/IdempotentNormalForms/BlockChiOneFullOf.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/CharacterColumnKernels/IdempotentNormalForms/BlockChiOneFullOf.lean#L17-L20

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
open Formalism.NG.IdempotentColumnIndexImages

theorem Formalism.NG.IdempotentColumnIndexImages.sum_image_colIdx {ι ι' : Type*} [Fintype ι] [DecidableEq ι'] (colIdx : ι → ι')
    (hinj : Function.Injective colIdx) (f : ι' → ℕ∞) :
    ∑ w ∈ (univ : Finset ι).image colIdx, f w = ∑ l : ι, f (colIdx l) := by sorry
