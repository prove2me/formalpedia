-- Prove2me | Theorems.hex_a8.hex_a4.Thm_LateralTheory_EtaleFoundations_SteenPf_bd_sub
-- name    : LateralTheory.EtaleFoundations.SteenPf.bd_sub
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:24:23.384326+00:00
-- url     : https://prove2.me/theorems/a8a4678a-eb5c-582d-9309-8edf9469f3a1
-- title:
--   Steen Pf: bd sub
-- statement:
--   The Steen Pf construction uses the bd sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtalePrismAlexanderWhitneyHomotopyOfRelations.lean#L59-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtalePrismAlexanderWhitneyHomotopyOfRelations.lean#L59-L63

import Definitions.hex_83.hex_82.Def_Development_EtaleCohomology_TateTwists_PrismAlexanderWhitneySwapChainHomotopy
import Definitions.hex_67.hex_e6.Def_Development_EtaleCohomology_TateTwists_EtalePrismAlexanderWhitneyHomotopyOfRelations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.SteenPf

theorem LateralTheory.EtaleFoundations.SteenPf.bd_sub {N : ℕ} (a b : Pr N →₀ ℤ) : Pr.bd (a - b) = Pr.bd a - Pr.bd b := by sorry
