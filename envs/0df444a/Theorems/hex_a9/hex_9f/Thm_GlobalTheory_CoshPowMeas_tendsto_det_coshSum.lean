-- Prove2me | Theorems.hex_a9.hex_9f.Thm_GlobalTheory_CoshPowMeas_tendsto_det_coshSum
-- name    : GlobalTheory.CoshPowMeas.tendsto_det_coshSum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:39:49.601922+00:00
-- url     : https://prove2.me/theorems/a99fbde4-5495-5739-89d9-f35e9fca8e50
-- title:
--   Cosh Pow Meas: tendsto det cosh Sum
-- statement:
--   The Cosh Pow Meas construction uses the tendsto det cosh Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MeasurableCoshPow.lean#L113-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MeasurableCoshPow.lean#L113-L117

import Mathlib
import Definitions.hex_cb.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StarMulOfMemKc
import Definitions.hex_2d.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsContinuousOnPolarLog
import Definitions.hex_46.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasurableCoshPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CoshPowMeas
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU GlobalTheory.IndefiniteRowSideFullHecke.CartanCoshPower GlobalTheory.CartanInt Matrix MeasureTheory
open Filter Topology
variable {p q : ℕ}

theorem GlobalTheory.CoshPowMeas.tendsto_det_coshSum (B : Matrix (Fin p) (Fin q) ℂ) :
    Tendsto (fun n => (coshSum n B).det.re) atTop
      (𝓝 (∏ i ∈ Finset.range (min p q), Real.cosh (singVal B i))) := by sorry
