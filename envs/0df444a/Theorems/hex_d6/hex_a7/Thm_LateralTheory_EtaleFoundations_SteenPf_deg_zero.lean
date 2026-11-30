-- Prove2me | Theorems.hex_d6.hex_a7.Thm_LateralTheory_EtaleFoundations_SteenPf_deg_zero
-- name    : LateralTheory.EtaleFoundations.SteenPf.deg_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:24:13.29834+00:00
-- url     : https://prove2.me/theorems/d6a72c66-3f7d-5fae-928a-ff3383134908
-- title:
--   Steen Pf: deg zero
-- statement:
--   The Steen Pf construction uses the deg zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtalePrismAlexanderWhitneyHomotopyOfRelations.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtalePrismAlexanderWhitneyHomotopyOfRelations.lean#L18-L19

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

theorem LateralTheory.EtaleFoundations.SteenPf.deg_zero {N k : ℕ} : Pr.Deg k (0 : Pr N →₀ ℤ) := by sorry
