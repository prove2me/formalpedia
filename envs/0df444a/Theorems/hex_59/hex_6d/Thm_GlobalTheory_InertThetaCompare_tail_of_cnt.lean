-- Prove2me | Theorems.hex_59.hex_6d.Thm_GlobalTheory_InertThetaCompare_tail_of_cnt
-- name    : GlobalTheory.InertThetaCompare.tail_of_cnt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T12:34:48.518528+00:00
-- url     : https://prove2.me/theorems/596d3265-a89a-58da-8177-fe53fedba7fb
-- title:
--   Inert Theta Compare: tail of cnt
-- statement:
--   The Inert Theta Compare construction uses the tail of cnt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsAntiJFrame.lean#L221-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsAntiJFrame.lean#L221-L233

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

theorem GlobalTheory.InertThetaCompare.tail_of_cnt (hU : IsUnramInv ϖ σ q) {d μ : List ℤ} (h : Good n d) (h' : Good n μ)
    (hc : cnt σ n ϖ μ (fun j => d.getD j.1 0) ≠ 0) (k : Fin n) :
    ∑ i ∈ Finset.Ici k, μ.getD i.1 0 ≤ ∑ i ∈ Finset.Ici k, d.getD i.1 0 := by sorry
