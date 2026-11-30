-- Prove2me | Theorems.hex_9f.hex_6e.Thm_P2M_LateralTheory_EtaleFoundations_AcycPf__succ_cone_353ac3845667
-- name    : P2M_LateralTheory_EtaleFoundations_AcycPf__succ_cone_353ac3845667
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:26:22.549617+00:00
-- url     : https://prove2.me/theorems/9f6e49d7-c81b-5ada-8c6a-6c650152e942
-- title:
--   P2 M Lateral Theory Etale Foundations Acyc Pf  succ cone 353ac3845667: P2 M Lateral Theory Etale Foundations Acyc Pf  succ cone 353ac3845667
-- statement:
--   The P2 M Lateral Theory Etale Foundations Acyc Pf  succ cone 353ac3845667 construction uses the P2 M Lateral Theory Etale Foundations Acyc Pf  succ cone 353ac3845667 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/LeafAcycPf.lean#L34-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/LeafAcycPf.lean#L34-L39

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

theorem P2M_LateralTheory_EtaleFoundations_AcycPf__succ_cone_353ac3845667 {p N : ℕ} (a : SimplexCategory.mk (p + 1) ⟶ SimplexCategory.mk N) (i : Fin (p + 2)) :
    SimplexCategory.δ i.succ ≫ cone a = cone (SimplexCategory.δ i ≫ a) := by sorry

alias «LateralTheory».«EtaleFoundations».«AcycPf».«δsucc_cone» := P2M_LateralTheory_EtaleFoundations_AcycPf__succ_cone_353ac3845667
