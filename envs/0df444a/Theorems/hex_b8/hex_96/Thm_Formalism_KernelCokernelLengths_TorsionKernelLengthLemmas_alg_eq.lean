-- Prove2me | Theorems.hex_b8.hex_96.Thm_Formalism_KernelCokernelLengths_TorsionKernelLengthLemmas_alg_eq
-- name    : Formalism.KernelCokernelLengths.TorsionKernelLengthLemmas.alg_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T20:09:12.560177+00:00
-- url     : https://prove2.me/theorems/b8961ce9-c4e9-4fad-b7ea-7dd63bd9c5d7
-- title:
--   Torsion Kernel Length Lemmas: alg eq
-- statement:
--   The Torsion Kernel Length Lemmas construction uses the alg eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/TorsKer.lean#L46-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/TorsKer.lean#L46-L47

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

theorem Formalism.KernelCokernelLengths.TorsionKernelLengthLemmas.alg_eq (a : O) :
    algebraMap O (PowerSeries O ⧸ J ℓ n k) a = Ideal.Quotient.mk (J ℓ n k) (C a) := by sorry
