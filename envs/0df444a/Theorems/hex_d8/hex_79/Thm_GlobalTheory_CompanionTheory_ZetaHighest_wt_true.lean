-- Prove2me | Theorems.hex_d8.hex_79.Thm_GlobalTheory_CompanionTheory_ZetaHighest_wt_true
-- name    : GlobalTheory.CompanionTheory.ZetaHighest.wt_true
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T12:24:33.666195+00:00
-- url     : https://prove2.me/theorems/d879c35c-6df1-44c0-b6f1-d57fc6b32412
-- title:
--   Zeta Highest: wt true
-- statement:
--   The Zeta Highest construction uses the wt true property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/BlkStrictMono.lean#L107-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/BlkStrictMono.lean#L107-L130

import Mathlib
import Definitions.hex_4b.hex_9a.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_DiscreteSeriesCharacters_CapelliDeterminantBlockProduct
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_e8.hex_10.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_BlkStrictMono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ZetaHighest
open CompanionTheory.D.DSIC Formalism.REAL
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.ZetaHighest.wt_true (ε : Fin n → Bool) (c : Fin n) (hc : ε c = true) :
    wtA (A1 ε) c = ((univ.filter fun b => b < c ∧ ε b ≠ ε c).card : ℝ) := by sorry
