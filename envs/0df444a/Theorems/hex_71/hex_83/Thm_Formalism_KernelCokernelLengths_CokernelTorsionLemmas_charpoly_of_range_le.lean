-- Prove2me | Theorems.hex_71.hex_83.Thm_Formalism_KernelCokernelLengths_CokernelTorsionLemmas_charpoly_of_range_le
-- name    : Formalism.KernelCokernelLengths.CokernelTorsionLemmas.charpoly_of_range_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T20:11:29.871796+00:00
-- url     : https://prove2.me/theorems/7183352e-ac1a-4aeb-8d12-14f8b127d92d
-- title:
--   Cokernel Torsion Lemmas: charpoly of range le
-- statement:
--   The Cokernel Torsion Lemmas construction uses the charpoly of range le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/CokerTors.lean#L8-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/CokerTors.lean#L8-L75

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

theorem Formalism.KernelCokernelLengths.CokernelTorsionLemmas.charpoly_of_range_le {R : Type} [CommRing R] [IsDomain R] {M : Type} [AddCommGroup M]
    [Module R M] [Module.Free R M] [Module.Finite R M]
    (S : Submodule R M) [Module.Free R S] [Module.Finite R S] [Module.Free R (M ⧸ S)]
    [Module.Finite R (M ⧸ S)] (d : Module.End R M) (hd : ∀ m, d m ∈ S) :
    d.charpoly = (d.restrict (p := S) (q := S) (fun x _ => hd x)).charpoly *
      X ^ finrank R (M ⧸ S) := by sorry
