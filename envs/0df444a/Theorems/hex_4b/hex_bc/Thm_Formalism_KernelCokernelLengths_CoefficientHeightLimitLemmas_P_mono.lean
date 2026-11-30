-- Prove2me | Theorems.hex_4b.hex_bc.Thm_Formalism_KernelCokernelLengths_CoefficientHeightLimitLemmas_P_mono
-- name    : Formalism.KernelCokernelLengths.CoefficientHeightLimitLemmas.P_mono
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T20:03:27.113046+00:00
-- url     : https://prove2.me/theorems/4bbc80ea-fd6e-4480-a5f9-800ec7a61b5a
-- title:
--   Coefficient Height Limit Lemmas: P mono
-- statement:
--   The Coefficient Height Limit Lemmas construction uses the P mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/HCoefLim.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/HCoefLim.lean#L16-L19

import Definitions.hex_73.hex_38.Def_Formalism_JumpKernelCokernel_Statement
import Definitions.hex_bd.hex_27.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_HCoefLim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.KernelCokernelLengths Formalism.KernelCokernelLengths.CoefficientHeightLimitLemmas

theorem Formalism.KernelCokernelLengths.CoefficientHeightLimitLemmas.P_mono {s t : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) : P t ≤ P s := by sorry
