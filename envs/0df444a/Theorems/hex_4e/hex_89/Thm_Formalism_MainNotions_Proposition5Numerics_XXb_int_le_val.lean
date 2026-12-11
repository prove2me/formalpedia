-- Prove2me | Theorems.hex_4e.hex_89.Thm_Formalism_MainNotions_Proposition5Numerics_XXb_int_le_val
-- name    : Formalism.MainNotions.Proposition5Numerics.XXb.int_le_val
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:08:19.852974+00:00
-- url     : https://prove2.me/theorems/4e8923b3-4e52-5997-a632-7fd2c97f5e4a
-- title:
--   XXb: int le val
-- statement:
--   The XXb construction uses the int le val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/ThresholdGeOddPosition.lean#L138-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/ThresholdGeOddPosition.lean#L138-L143

import Definitions.hex_b2.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PosULeIff
import Definitions.hex_46.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PosTLSurj
import Definitions.hex_ce.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ThresholdGeOddPosition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.Proposition5Numerics.XXb

theorem Formalism.MainNotions.Proposition5Numerics.XXb.int_le_val {z : ℤ} {t : ℝ} {v : WithTop ℤ} (h1 : (z : ℝ) ≤ t) (h2 : ((⌈t⌉ : ℤ) : WithTop ℤ) ≤ v) :
    ((z : ℤ) : WithTop ℤ) ≤ v := by sorry
