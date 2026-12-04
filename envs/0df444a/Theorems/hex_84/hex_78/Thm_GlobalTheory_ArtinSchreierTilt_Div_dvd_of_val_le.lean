-- Prove2me | Theorems.hex_84.hex_78.Thm_GlobalTheory_ArtinSchreierTilt_Div_dvd_of_val_le
-- name    : GlobalTheory.ArtinSchreierTilt.Div.dvd_of_val_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:08:38.238618+00:00
-- url     : https://prove2.me/theorems/8478d90a-9800-55e7-bf10-e5b890baa8f2
-- title:
--   Div: dvd of val le
-- statement:
--   The Div construction uses the dvd of val le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusSubOneSurjectiveWittTilt.lean#L46-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusSubOneSurjectiveWittTilt.lean#L46-L86

import Mathlib
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_87.hex_85.Def_Formalism_SharpRestriction_LevelLetterCocycles_ElementDenominator
import Definitions.hex_bb.hex_4a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ASWitt
import Definitions.hex_19.hex_b1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ASRoot
import Definitions.hex_70.hex_a0.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ASSmall
import Definitions.hex_2d.hex_0e.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ASGlue
import Definitions.hex_e5.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusSubOneSurjectiveWittTilt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ArtinSchreierTilt
open Formalism.BasicNotions.Loc
open GlobalTheory.ArtinSchreierTilt.Div
open scoped NNReal
open Ideal
variable {K : Type*} [Field K] {v : Valuation K ℝ≥0} {O : Type*} [CommRing O] [Algebra O K]
  {p : ℕ} [Fact p.Prime] [Fact (¬ IsUnit (p : O))] [IsAdicComplete (span {(p : O)}) O]
variable (hv : v.Integers O)
include hv

theorem GlobalTheory.ArtinSchreierTilt.Div.dvd_of_val_le (x y : PreTilt O p)
    (h : PreTilt.val K v O hv p x ≤ PreTilt.val K v O hv p y) : y ∣ x := by sorry
