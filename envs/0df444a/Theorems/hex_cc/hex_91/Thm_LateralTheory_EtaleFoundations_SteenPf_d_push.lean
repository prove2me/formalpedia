-- Prove2me | Theorems.hex_cc.hex_91.Thm_LateralTheory_EtaleFoundations_SteenPf_d_push
-- name    : LateralTheory.EtaleFoundations.SteenPf.d_push
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:30:32.893169+00:00
-- url     : https://prove2.me/theorems/cc914396-5fdf-502b-87ae-449c0ee77dc1
-- title:
--   Steen Pf: d push
-- statement:
--   The Steen Pf construction uses the d push property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/SteenrodPrismChainDifferentialSquaredEqZeroOfEta.lean#L27-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/SteenrodPrismChainDifferentialSquaredEqZeroOfEta.lean#L27-L33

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

theorem LateralTheory.EtaleFoundations.SteenPf.d_push {N M : ℕ} (θ : SimplexCategory.mk N ⟶ SimplexCategory.mk M) (c : Pr N →₀ ℤ) :
    Pr.d M (Pr.push θ c) = Pr.push θ (Pr.d N c) := by sorry
