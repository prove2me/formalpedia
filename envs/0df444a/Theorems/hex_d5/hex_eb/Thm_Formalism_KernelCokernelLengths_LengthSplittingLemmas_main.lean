-- Prove2me | Theorems.hex_d5.hex_eb.Thm_Formalism_KernelCokernelLengths_LengthSplittingLemmas_main
-- name    : Formalism.KernelCokernelLengths.LengthSplittingLemmas.main
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T19:28:59.217517+00:00
-- url     : https://prove2.me/theorems/d5ebc21d-b7d6-5fec-a9e6-84e5e90d3d92
-- title:
--   Length Splitting Lemmas: main
-- statement:
--   The Length Splitting Lemmas construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/LenSplit.lean#L5-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/LenSplit.lean#L5-L60

import Definitions.hex_73.hex_38.Def_Formalism_JumpKernelCokernel_Statement
import Definitions.hex_22.hex_78.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_LenSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.KernelCokernelLengths Formalism.KernelCokernelLengths.LengthSplittingLemmas

theorem Formalism.KernelCokernelLengths.LengthSplittingLemmas.main (O : Type) [CommRing O] (R : Type) [AddCommGroup R] [Module O R]
    (π : Module.End O R) (R' R'' : Submodule O R) (h : R' ≤ R'') :
    Module.length O (R ⧸ (R' ⊔ LinearMap.range π)) ≤
      Module.length O (R ⧸ (R'' ⊔ LinearMap.range π)) +
        Module.length O (↥R'' ⧸ (R' ⊔ R''.map π).comap R''.subtype) := by sorry
