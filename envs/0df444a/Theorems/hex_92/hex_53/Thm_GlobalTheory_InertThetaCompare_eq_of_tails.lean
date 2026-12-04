-- Prove2me | Theorems.hex_92.hex_53.Thm_GlobalTheory_InertThetaCompare_eq_of_tails
-- name    : GlobalTheory.InertThetaCompare.eq_of_tails
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T12:21:24.173835+00:00
-- url     : https://prove2.me/theorems/92530328-34b5-53a3-ba56-6da00cd3d99b
-- title:
--   Inert Theta Compare: eq of tails
-- statement:
--   The Inert Theta Compare construction uses the eq of tails property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsAntiJFrame.lean#L46-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsAntiJFrame.lean#L46-L54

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

theorem GlobalTheory.InertThetaCompare.eq_of_tails {n : ℕ} {a b : Fin n → ℤ} (h : ∀ k, ∑ i ∈ Finset.Ici k, a i = ∑ i ∈ Finset.Ici k, b i) :
    a = b := by sorry
