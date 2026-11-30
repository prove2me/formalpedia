-- Prove2me | Theorems.hex_74.hex_61.Thm_LateralTheory_EtaleFoundations_SteenPf_WaPf_tau_push
-- name    : LateralTheory.EtaleFoundations.SteenPf.WaPf.tau_push
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:30:26.664552+00:00
-- url     : https://prove2.me/theorems/74611630-a329-5c95-93b6-1e49c531c41e
-- title:
--   Wa Pf: tau push
-- statement:
--   The Wa Pf construction uses the tau push property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/LeafWaPf.lean#L58-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/LeafWaPf.lean#L58-L64

import Definitions.hex_67.hex_e6.Def_Development_EtaleCohomology_TateTwists_EtalePrismAlexanderWhitneyHomotopyOfRelations
import Definitions.hex_c0.hex_68.Def_Development_EtaleCohomology_TateTwists_LeafWaPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.SteenPf LateralTheory.EtaleFoundations.SteenPf.WaPf

theorem LateralTheory.EtaleFoundations.SteenPf.WaPf.tau_push {N M : ℕ} (θ : SimplexCategory.mk N ⟶ SimplexCategory.mk M) (c : Pr N →₀ ℤ) :
    tau M (Pr.push θ c) = Pr.push θ (tau N c) := by sorry
