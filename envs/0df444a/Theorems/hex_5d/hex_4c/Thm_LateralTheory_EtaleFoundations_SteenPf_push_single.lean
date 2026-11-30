-- Prove2me | Theorems.hex_5d.hex_4c.Thm_LateralTheory_EtaleFoundations_SteenPf_push_single
-- name    : LateralTheory.EtaleFoundations.SteenPf.push_single
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:30:33.734192+00:00
-- url     : https://prove2.me/theorems/5d4cfd6c-8107-5722-9aee-1dbbf2b2f04f
-- title:
--   Steen Pf: push single
-- statement:
--   The Steen Pf construction uses the push single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/SteenrodPrismChainDifferentialSquaredEqZeroOfEta.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/SteenrodPrismChainDifferentialSquaredEqZeroOfEta.lean#L23-L25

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

theorem LateralTheory.EtaleFoundations.SteenPf.push_single {N M : ℕ} (θ : SimplexCategory.mk N ⟶ SimplexCategory.mk M) (z : Pr N) (n : ℤ) :
    Pr.push θ (Finsupp.single z n) = Finsupp.single ⟨z.1, z.2.1, z.2.2.1 ≫ θ, z.2.2.2 ≫ θ⟩ n := by sorry
