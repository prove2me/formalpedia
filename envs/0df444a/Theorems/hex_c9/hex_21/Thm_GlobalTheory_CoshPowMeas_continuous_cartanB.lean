-- Prove2me | Theorems.hex_c9.hex_21.Thm_GlobalTheory_CoshPowMeas_continuous_cartanB
-- name    : GlobalTheory.CoshPowMeas.continuous_cartanB
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:40:16.859929+00:00
-- url     : https://prove2.me/theorems/c9216e93-1e88-5e18-9ef9-684731635e41
-- title:
--   Cosh Pow Meas: continuous cartan B
-- statement:
--   The Cosh Pow Meas construction uses the continuous cartan B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MeasurableCoshPow.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MeasurableCoshPow.lean#L12-L19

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

theorem GlobalTheory.CoshPowMeas.continuous_cartanB : Continuous (cartanB : UpqT p q → Matrix (Fin p) (Fin q) ℂ) := by sorry
