-- Prove2me | Theorems.hex_c5.hex_d4.Thm_P2M_LateralTheory_EtaleFoundations_SteenPf_push_d__281c6697d51f
-- name    : P2M_LateralTheory_EtaleFoundations_SteenPf_push_d__281c6697d51f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:30:38.734693+00:00
-- url     : https://prove2.me/theorems/c5d45396-2a4d-53de-b19a-698aeb222f31
-- title:
--   P2 M Lateral Theory Etale Foundations Steen Pf push d  281c6697d51f: P2 M Lateral Theory Etale Foundations Steen Pf push d  281c6697d51f
-- statement:
--   The P2 M Lateral Theory Etale Foundations Steen Pf push d  281c6697d51f construction uses the P2 M Lateral Theory Etale Foundations Steen Pf push d  281c6697d51f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/SteenrodPrismChainDifferentialSquaredEqZeroOfEta.lean#L15-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/SteenrodPrismChainDifferentialSquaredEqZeroOfEta.lean#L15-L21

import Definitions.hex_67.hex_e6.Def_Development_EtaleCohomology_TateTwists_EtalePrismAlexanderWhitneyHomotopyOfRelations
import Definitions.hex_47.hex_ff.Def_Development_EtaleCohomology_TateTwists_SteenrodPrismChainDifferentialSquaredEqZeroOfEta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.SteenPf

theorem P2M_LateralTheory_EtaleFoundations_SteenPf_push_d__281c6697d51f {N M : ℕ} (θ : SimplexCategory.mk N ⟶ SimplexCategory.mk M) (z : Pr N) :
    Pr.push θ z.d₂ = Pr.d₂ (N := M) ⟨z.1, z.2.1, z.2.2.1 ≫ θ, z.2.2.2 ≫ θ⟩ := by sorry

alias «LateralTheory».«EtaleFoundations».«SteenPf».«push_d₂» := P2M_LateralTheory_EtaleFoundations_SteenPf_push_d__281c6697d51f
