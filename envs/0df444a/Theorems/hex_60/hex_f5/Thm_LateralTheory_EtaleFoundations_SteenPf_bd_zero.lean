-- Prove2me | Theorems.hex_60.hex_f5.Thm_LateralTheory_EtaleFoundations_SteenPf_bd_zero
-- name    : LateralTheory.EtaleFoundations.SteenPf.bd_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:24:12.863451+00:00
-- url     : https://prove2.me/theorems/60f5a836-6183-544d-9eef-76df773ba04f
-- title:
--   Steen Pf: bd zero
-- statement:
--   The Steen Pf construction uses the bd zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtalePrismAlexanderWhitneyHomotopyOfRelations.lean#L65-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtalePrismAlexanderWhitneyHomotopyOfRelations.lean#L65-L66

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

theorem LateralTheory.EtaleFoundations.SteenPf.bd_zero {N : ℕ} : Pr.bd (0 : Pr N →₀ ℤ) = 0 := by sorry
