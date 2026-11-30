-- Prove2me | Theorems.hex_a1.hex_1b.Thm_P2M_LateralTheory_EtaleFoundations_PrimPf_eval_prod__0_4f001b960016
-- name    : P2M_LateralTheory_EtaleFoundations_PrimPf_eval_prod__0_4f001b960016
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:26:14.656587+00:00
-- url     : https://prove2.me/theorems/a11ba75b-84fd-4393-ae9a-7491dde21134
-- title:
--   P2 M Lateral Theory Etale Foundations Prim Pf eval prod  0 4f001b960016: P2 M Lateral Theory Etale Foundations Prim Pf eval prod  0 4f001b960016
-- statement:
--   The P2 M Lateral Theory Etale Foundations Prim Pf eval prod  0 4f001b960016 construction uses the P2 M Lateral Theory Etale Foundations Prim Pf eval prod  0 4f001b960016 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/CyclotomicPrimitiveRootProductIdentitiesOfAdjoin.lean#L121-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/CyclotomicPrimitiveRootProductIdentitiesOfAdjoin.lean#L121-L123

import Definitions.hex_60.hex_f6.Def_Development_EtaleCohomology_TateTwists_PrimitiveRootsOfUnityBasicIdentities
import Definitions.hex_e4.hex_5e.Def_Development_EtaleCohomology_TateTwists_CyclotomicPrimitiveRootProductIdentitiesOfAdjoin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Finset GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.PrimPf

theorem P2M_LateralTheory_EtaleFoundations_PrimPf_eval_prod__0_4f001b960016 {q : ℕ} {A : Type} [CommRing A] (ζ : Prim q A) (y : A) (s : Finset ℕ) :
    eval₂ (ψ ζ) y (∏ a ∈ s, (X - C (θ q ^ a))) = ∏ a ∈ s, (y - ζ.1 ^ a) := by sorry

alias «LateralTheory».«EtaleFoundations».«PrimPf».«eval_prod_ψ0» := P2M_LateralTheory_EtaleFoundations_PrimPf_eval_prod__0_4f001b960016
