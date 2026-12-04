-- Prove2me | Theorems.hex_6a.hex_13.Thm_GlobalTheory_InertThetaCompare_exists_antiJ_frame
-- name    : GlobalTheory.InertThetaCompare.exists_antiJ_frame
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T12:33:35.794997+00:00
-- url     : https://prove2.me/theorems/6a139322-521b-5ba9-8210-2a40b0744ec7
-- title:
--   Inert Theta Compare: exists anti J frame
-- statement:
--   The Inert Theta Compare construction uses the exists anti J frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsAntiJFrame.lean#L310-L348
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsAntiJFrame.lean#L310-L348

import Mathlib
import Definitions.hex_25.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_InertPlaceSetting
import Definitions.hex_dd.hex_75.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_SphericalThetaInertPlaces
import Definitions.hex_d2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPlaceHeckeDoubleCosetsInverseRepsLabel
import Definitions.hex_a5.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryDivisorDualLabel
import Definitions.hex_5e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAntiJFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG Formalism.IndefR.Mult
open GlobalTheory GlobalTheory.InertThetaCompare
open IsDedekindDomain NumberField GlobalTheory.InertDoubleCoset GlobalTheory.SelfDualGenus
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}
  {σ : v.adicCompletion K →+* v.adicCompletion K} {n q : ℕ} {ϖ : v.adicCompletion K}

theorem GlobalTheory.InertThetaCompare.exists_antiJ_frame (hU : IsUnramInv ϖ σ q) (n : ℕ) :
    ∃ h ∈ GLint (Fin n) (intL (v.adicCompletion K)), cT σ h.1 * 1 * h.1 = antiJ (v.adicCompletion K) n := by sorry
