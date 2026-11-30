-- Prove2me | Theorems.hex_5f.hex_f8.Thm_Formalism_KernelCokernelLengths_RowDegreeJointLemmas_aR_nonneg
-- name    : Formalism.KernelCokernelLengths.RowDegreeJointLemmas.aR_nonneg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T21:40:58.18402+00:00
-- url     : https://prove2.me/theorems/5ff8ae4c-a513-4a80-bc11-110bac417f1b
-- title:
--   Row Degree Joint Lemmas: a R nonneg
-- statement:
--   The Row Degree Joint Lemmas construction uses the a R nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/RowDJoint.lean#L7-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/RowDJoint.lean#L7-L17

import Definitions.hex_fd.hex_3b.Def_Formalism_JumpKernelCokernel_LemmaDJoint
import Definitions.hex_c3.hex_06.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_ThickB
import Definitions.hex_ac.hex_dd.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_ExpRowD
import Definitions.hex_d7.hex_34.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_RowDJoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.KernelCokernelLengths Formalism.KernelCokernelLengths.RowDegreeJointLemmas

theorem Formalism.KernelCokernelLengths.RowDegreeJointLemmas.aR_nonneg (ℓ : ℕ) (hℓ : 11 ≤ ℓ) (H : ℕ) : 0 ≤ Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.aR ℓ H := by sorry
