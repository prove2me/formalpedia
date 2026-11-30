-- Prove2me | Theorems.hex_b7.hex_ad.Thm_Formalism_KernelCokernelLengths_CokernelTorsionLemmas_eq_of_mul_X_pow
-- name    : Formalism.KernelCokernelLengths.CokernelTorsionLemmas.eq_of_mul_X_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T20:11:39.326008+00:00
-- url     : https://prove2.me/theorems/b7adb6fb-49f9-4335-9cf8-a45789def939
-- title:
--   Cokernel Torsion Lemmas: eq of mul X pow
-- statement:
--   The Cokernel Torsion Lemmas construction uses the eq of mul X pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/CokerTors.lean#L81-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/CokerTors.lean#L81-L94

import Definitions.hex_73.hex_38.Def_Formalism_JumpKernelCokernel_Statement
import Definitions.hex_c2.hex_94.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_DetLen
import Definitions.hex_c6.hex_29.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_CokerTors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Module
open Formalism Formalism.KernelCokernelLengths Formalism.KernelCokernelLengths.CokernelTorsionLemmas

theorem Formalism.KernelCokernelLengths.CokernelTorsionLemmas.eq_of_mul_X_pow {R : Type} [CommRing R] [IsDomain R] (P Q : R[X]) (k r : ℕ)
    (hP : P.coeff 0 ≠ 0) (hQ : Q.coeff 0 ≠ 0) (h : P * X ^ r = X ^ k * Q) : P = Q := by sorry
