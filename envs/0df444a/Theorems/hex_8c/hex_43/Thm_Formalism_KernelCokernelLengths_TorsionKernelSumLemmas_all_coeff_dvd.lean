-- Prove2me | Theorems.hex_8c.hex_43.Thm_Formalism_KernelCokernelLengths_TorsionKernelSumLemmas_all_coeff_dvd
-- name    : Formalism.KernelCokernelLengths.TorsionKernelSumLemmas.all_coeff_dvd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T19:32:29.62669+00:00
-- url     : https://prove2.me/theorems/8c431219-4ba5-5541-986c-999f676ebb6b
-- title:
--   Torsion Kernel Sum Lemmas: all coeff dvd
-- statement:
--   The Torsion Kernel Sum Lemmas construction uses the all coeff dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/TorsKerSum.lean#L94-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/TorsKerSum.lean#L94-L110

import Definitions.hex_73.hex_38.Def_Formalism_JumpKernelCokernel_Statement
import Definitions.hex_dd.hex_91.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_TorsKerSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.KernelCokernelLengths Formalism.KernelCokernelLengths.TorsionKernelSumLemmas
open PowerSeries
variable {O : Type} [CommRing O]

theorem Formalism.KernelCokernelLengths.TorsionKernelSumLemmas.all_coeff_dvd (ℓ : O) (n k : ℕ) (p : PowerSeries O) (hp : (X - C ℓ) * p ∈ J ℓ n k)
    (htop : ℓ ^ k ∣ coeff (n - 1) p) : ∀ i < n, ℓ ^ k ∣ coeff i p := by sorry
