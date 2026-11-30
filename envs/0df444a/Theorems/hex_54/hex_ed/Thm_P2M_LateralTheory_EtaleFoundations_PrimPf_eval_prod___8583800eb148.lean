-- Prove2me | Theorems.hex_54.hex_ed.Thm_P2M_LateralTheory_EtaleFoundations_PrimPf_eval_prod___8583800eb148
-- name    : P2M_LateralTheory_EtaleFoundations_PrimPf_eval_prod___8583800eb148
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:25:57.425971+00:00
-- url     : https://prove2.me/theorems/54edb9b6-ae0f-5b41-a96e-9e3c7be06a16
-- title:
--   P2 M Lateral Theory Etale Foundations Prim Pf eval prod   8583800eb148: P2 M Lateral Theory Etale Foundations Prim Pf eval prod   8583800eb148
-- statement:
--   The P2 M Lateral Theory Etale Foundations Prim Pf eval prod   8583800eb148 construction uses the P2 M Lateral Theory Etale Foundations Prim Pf eval prod   8583800eb148 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/CyclotomicPrimitiveRootProductIdentitiesOfAdjoin.lean#L117-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/CyclotomicPrimitiveRootProductIdentitiesOfAdjoin.lean#L117-L119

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

theorem P2M_LateralTheory_EtaleFoundations_PrimPf_eval_prod___8583800eb148 {q : ℕ} {A : Type} [CommRing A] (ζ : Prim q A) (y : A) (s : Finset ℕ) (f : ℕ → ℕ) :
    eval₂ (ψ ζ) y (∏ a ∈ s, (X - C (θ q ^ f a))) = ∏ a ∈ s, (y - ζ.1 ^ f a) := by sorry

alias «LateralTheory».«EtaleFoundations».«PrimPf».«eval_prod_ψ» := P2M_LateralTheory_EtaleFoundations_PrimPf_eval_prod___8583800eb148
