-- Prove2me | Theorems.hex_70.hex_5d.Thm_GlobalTheory_CovIdeal_covAt_lat
-- name    : GlobalTheory.CovIdeal.covAt_lat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:37:56.323787+00:00
-- url     : https://prove2.me/theorems/705d3aa5-3735-56fd-940a-f2fbdf876baa
-- title:
--   Cov Ideal: cov At lat
-- statement:
--   The Cov Ideal construction uses the cov At lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsLatticeCovolumeInverseIdeal.lean#L96-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsLatticeCovolumeInverseIdeal.lean#L96-L105

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_34.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolEqOfAedisjoint
import Definitions.hex_84.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TranslatedLatticeAtInfinityFullCovolumeDual
import Definitions.hex_13.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsLatticeCovolumeInverseIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.OrbitTerm Module
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.CovIdeal
open GlobalTheory.LatFacts
variable (E : Type) [Field E] [NumberField E]

theorem GlobalTheory.CovIdeal.covAt_lat [IsTotallyComplex E] (I : (FractionalIdeal (𝓞 E)⁰ E)ˣ) :
    covAt E 1 (latAt E 1 (lat E I.1) (oneInf E 1)) =
      (FractionalIdeal.absNorm I.1 : ℝ) * Formalism.HermitianLatticesTheory.vInv E ^ Formalism.HermitianLatticesTheory.fDeg E := by sorry
