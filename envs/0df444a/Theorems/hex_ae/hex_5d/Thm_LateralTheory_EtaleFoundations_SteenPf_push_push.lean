-- Prove2me | Theorems.hex_ae.hex_5d.Thm_LateralTheory_EtaleFoundations_SteenPf_push_push
-- name    : LateralTheory.EtaleFoundations.SteenPf.push_push
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:30:13.845135+00:00
-- url     : https://prove2.me/theorems/ae5da53c-fe28-5bb2-b68c-0a92bd26eb19
-- title:
--   Steen Pf: push push
-- statement:
--   The Steen Pf construction uses the push push property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/PrismBoundaryMapSquareZeroHolds.lean#L7-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/PrismBoundaryMapSquareZeroHolds.lean#L7-L11

import Definitions.hex_67.hex_e6.Def_Development_EtaleCohomology_TateTwists_EtalePrismAlexanderWhitneyHomotopyOfRelations
import Definitions.hex_3c.hex_03.Def_Development_EtaleCohomology_TateTwists_PrismBoundaryMapSquareZeroHolds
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

theorem LateralTheory.EtaleFoundations.SteenPf.push_push {N M K : ℕ} (θ : SimplexCategory.mk N ⟶ SimplexCategory.mk M)
    (θ' : SimplexCategory.mk M ⟶ SimplexCategory.mk K) (c : Pr N →₀ ℤ) :
    Pr.push θ' (Pr.push θ c) = Pr.push (θ ≫ θ') c := by sorry
