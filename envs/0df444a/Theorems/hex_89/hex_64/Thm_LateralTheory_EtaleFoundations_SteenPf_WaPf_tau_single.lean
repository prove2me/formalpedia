-- Prove2me | Theorems.hex_89.hex_64.Thm_LateralTheory_EtaleFoundations_SteenPf_WaPf_tau_single
-- name    : LateralTheory.EtaleFoundations.SteenPf.WaPf.tau_single
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:26:19.500003+00:00
-- url     : https://prove2.me/theorems/8964b2ef-e5e9-5006-b2f9-064bf92e30a4
-- title:
--   Wa Pf: tau single
-- statement:
--   The Wa Pf construction uses the tau single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/LeafWaPf.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/LeafWaPf.lean#L12-L14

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

theorem LateralTheory.EtaleFoundations.SteenPf.WaPf.tau_single {N : ℕ} (z : Pr N) (n : ℤ) :
    tau N (Finsupp.single z n) = Finsupp.single (swap z) (n * (-1 : ℤ) ^ (z.1 * z.2.1)) := by sorry
