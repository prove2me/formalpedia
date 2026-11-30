-- Prove2me | Theorems.hex_c8.hex_d3.Thm_LateralTheory_EtaleFoundations_SteenPf_deg_bd
-- name    : LateralTheory.EtaleFoundations.SteenPf.deg_bd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:24:09.371637+00:00
-- url     : https://prove2.me/theorems/c8d3827b-c40c-515b-82b4-a83714ba5be6
-- title:
--   Steen Pf: deg bd
-- statement:
--   The Steen Pf construction uses the deg bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtalePrismAlexanderWhitneyHomotopyOfRelations.lean#L27-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtalePrismAlexanderWhitneyHomotopyOfRelations.lean#L27-L35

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

theorem LateralTheory.EtaleFoundations.SteenPf.deg_bd {N k : ℕ} {c : Pr N →₀ ℤ} (hc : Pr.Deg k c) : Pr.Deg k (Pr.bd c) := by sorry
