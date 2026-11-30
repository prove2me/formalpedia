-- Prove2me | Theorems.hex_aa.hex_91.Thm_GlobalTheory_CoshPowMeas_prod_cosh_sPad
-- name    : GlobalTheory.CoshPowMeas.prod_cosh_sPad
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:39:34.376104+00:00
-- url     : https://prove2.me/theorems/aa914e73-9bcc-5148-b880-d4b9d5bd8bea
-- title:
--   Cosh Pow Meas: prod cosh s Pad
-- statement:
--   The Cosh Pow Meas construction uses the prod cosh s Pad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MeasurableCoshPow.lean#L98-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MeasurableCoshPow.lean#L98-L111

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

theorem GlobalTheory.CoshPowMeas.prod_cosh_sPad (B : Matrix (Fin p) (Fin q) ℂ) :
    ∏ j : Fin q, Real.cosh (sPad B j) = ∏ i ∈ Finset.range (min p q), Real.cosh (singVal B i) := by sorry
