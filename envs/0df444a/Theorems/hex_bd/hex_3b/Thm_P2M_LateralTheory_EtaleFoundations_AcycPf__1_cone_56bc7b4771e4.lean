-- Prove2me | Theorems.hex_bd.hex_3b.Thm_P2M_LateralTheory_EtaleFoundations_AcycPf__1_cone_56bc7b4771e4
-- name    : P2M_LateralTheory_EtaleFoundations_AcycPf__1_cone_56bc7b4771e4
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:30:38.924869+00:00
-- url     : https://prove2.me/theorems/bd3bcd5c-0e62-5698-b7a9-8b34c6c9696f
-- title:
--   P2 M Lateral Theory Etale Foundations Acyc Pf  1 cone 56bc7b4771e4: P2 M Lateral Theory Etale Foundations Acyc Pf  1 cone 56bc7b4771e4
-- statement:
--   The P2 M Lateral Theory Etale Foundations Acyc Pf  1 cone 56bc7b4771e4 construction uses the P2 M Lateral Theory Etale Foundations Acyc Pf  1 cone 56bc7b4771e4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/LeafAcycPf.lean#L41-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/LeafAcycPf.lean#L41-L45

import Definitions.hex_67.hex_e6.Def_Development_EtaleCohomology_TateTwists_EtalePrismAlexanderWhitneyHomotopyOfRelations
import Definitions.hex_40.hex_4f.Def_Development_EtaleCohomology_TateTwists_LeafAcycPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.EtC
noncomputable section
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.AcycPf

theorem P2M_LateralTheory_EtaleFoundations_AcycPf__1_cone_56bc7b4771e4 {N : ℕ} (a : SimplexCategory.mk 0 ⟶ SimplexCategory.mk N) :
    SimplexCategory.δ 1 ≫ cone a = v0 := by sorry

alias «LateralTheory».«EtaleFoundations».«AcycPf».«δ1_cone» := P2M_LateralTheory_EtaleFoundations_AcycPf__1_cone_56bc7b4771e4
