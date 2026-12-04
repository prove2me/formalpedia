-- Prove2me | Theorems.hex_c7.hex_9e.Thm_GlobalTheory_ArtinSchreierTilt_isAdicComplete_OC
-- name    : GlobalTheory.ArtinSchreierTilt.isAdicComplete_OC
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:55:51.452244+00:00
-- url     : https://prove2.me/theorems/c79ed174-a71c-5807-82e9-05f50ca1206d
-- title:
--   Artin Schreier Tilt: is Adic Complete OC
-- statement:
--   The Artin Schreier Tilt construction uses the is Adic Complete OC property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusSubOneSurjectiveWittTilt.lean#L115-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusSubOneSurjectiveWittTilt.lean#L115-L116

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
open scoped NNReal
open Ideal
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.ArtinSchreierTilt.isAdicComplete_OC : IsAdicComplete (span {(p : OC p)}) (OC p) := by sorry
