-- Prove2me | Theorems.hex_56.hex_47.Thm_GlobalTheory_InertThetaCompare_satU_indep
-- name    : GlobalTheory.InertThetaCompare.satU_indep
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T16:11:39.174914+00:00
-- url     : https://prove2.me/theorems/56474d5b-e326-53a1-9762-dd3d24921af5
-- title:
--   Inert Theta Compare: sat U indep
-- statement:
--   The Inert Theta Compare construction uses the sat U indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsAntiJFrame.lean#L254-L299
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsAntiJFrame.lean#L254-L299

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
open GlobalTheory.IndefiniteRowSideFullHecke.InertPlaceSetting
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {σ : L →+* L} {n q : ℕ} {ϖ : L}
local notation "⟪" b "⟫" => (((b : GU σ n) : GL (Fin n) L) : Matrix (Fin n) (Fin n) L)

theorem GlobalTheory.InertThetaCompare.satU_indep (hU : IsUnramInv ϖ σ q) (s : Finset (List ℤ)) (c : List ℤ → ℂ) (hs : ∀ d ∈ s, Good n d)
    (h : ∀ α : Fin (n / 2) → ℂ, (∀ l, α l ≠ 0) → ∑ d ∈ s, c d * SatU ϖ q (labInd σ n ϖ d) α = 0) :
    ∀ d ∈ s, c d = 0 := by sorry
