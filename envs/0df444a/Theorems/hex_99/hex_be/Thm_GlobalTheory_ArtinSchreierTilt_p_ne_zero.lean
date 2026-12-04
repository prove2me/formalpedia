-- Prove2me | Theorems.hex_99.hex_be.Thm_GlobalTheory_ArtinSchreierTilt_p_ne_zero
-- name    : GlobalTheory.ArtinSchreierTilt.p_ne_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:42:49.776928+00:00
-- url     : https://prove2.me/theorems/99be0d65-17b2-51a5-ad62-121cd8295411
-- title:
--   Artin Schreier Tilt: p ne zero
-- statement:
--   The Artin Schreier Tilt construction uses the p ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusSubOneSurjectiveWittTilt.lean#L108-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusSubOneSurjectiveWittTilt.lean#L108-L109

import Mathlib
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_87.hex_85.Def_Formalism_SharpRestriction_LevelLetterCocycles_ElementDenominator
import Definitions.hex_bb.hex_4a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ASWitt
import Definitions.hex_19.hex_b1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ASRoot
import Definitions.hex_70.hex_a0.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ASSmall
import Definitions.hex_2d.hex_0e.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ASGlue
import Definitions.hex_e5.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusSubOneSurjectiveWittTilt
import Theorems.hex_4f.hex_82.Thm_GlobalTheory_RingBasics_p_ne_zero
import Theorems.hex_d6.hex_e5.Thm_PrimeNeZero_Bridge_RingBasics_p_ne_zero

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
open scoped NNReal
open Ideal
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.ArtinSchreierTilt.p_ne_zero : (p : ℂ_[p]) ≠ 0 := by sorry
