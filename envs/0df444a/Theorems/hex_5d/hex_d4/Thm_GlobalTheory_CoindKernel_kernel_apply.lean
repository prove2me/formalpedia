-- Prove2me | Theorems.hex_5d.hex_d4.Thm_GlobalTheory_CoindKernel_kernel_apply
-- name    : GlobalTheory.CoindKernel.kernel_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:48:33.869139+00:00
-- url     : https://prove2.me/theorems/5dd40949-af24-5a5c-bbd5-3837669f0312
-- title:
--   Coind Kernel: kernel apply
-- statement:
--   The Coind Kernel construction uses the kernel apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInjectiveKernelCoindIntertwiningMap.lean#L82-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInjectiveKernelCoindIntertwiningMap.lean#L82-L84

import Mathlib
import Definitions.hex_b2.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockProductIsomorphism
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_31.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInjectiveKernelCoindIntertwiningMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.DIV GlobalTheory.FinGL GlobalTheory.Parabolic GlobalTheory.IndefiniteRowSideFullHecke.BlockProductIsomorphism
open GlobalTheory GlobalTheory.CoindKernel
variable {G : Type} [Group G] (P : Subgroup G) {V : Type} [AddCommGroup V] [Module ℂ V]
  (σ : Representation ℂ P V)
variable (P' : Subgroup G) {V' : Type} [AddCommGroup V'] [Module ℂ V']
  (σ' : Representation ℂ P' V')

theorem GlobalTheory.CoindKernel.kernel_apply (Φ : Representation.IntertwiningMap (Representation.coind P.subtype σ)
      (Representation.coind P'.subtype σ')) (g : G) (v : V) :
    kernel P σ P' σ' Φ g v = (Φ (delta P σ v)).1 g := by sorry
