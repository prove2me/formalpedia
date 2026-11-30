-- Prove2me | Theorems.hex_57.hex_50.Thm_Formalism_KernelCokernelLengths_TorsionKernelLengthLemmas_mk_eq_psi
-- name    : Formalism.KernelCokernelLengths.TorsionKernelLengthLemmas.mk_eq_psi
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T20:09:26.045534+00:00
-- url     : https://prove2.me/theorems/5750700c-fc45-4021-b3c3-41c31078574b
-- title:
--   Torsion Kernel Length Lemmas: mk eq psi
-- statement:
--   The Torsion Kernel Length Lemmas construction uses the mk eq psi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/TorsKer.lean#L58-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/TorsKer.lean#L58-L66

import Definitions.hex_73.hex_38.Def_Formalism_JumpKernelCokernel_Statement
import Definitions.hex_3b.hex_8c.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_TorsKer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.KernelCokernelLengths Formalism.KernelCokernelLengths.TorsionKernelLengthLemmas
open PowerSeries
variable {O : Type} [CommRing O] (ℓ : O) (n k : ℕ)

theorem Formalism.KernelCokernelLengths.TorsionKernelLengthLemmas.mk_eq_psi (p : PowerSeries O) :
    Ideal.Quotient.mk (J ℓ n k) p = ψ ℓ n k (trunc n p) := by sorry
