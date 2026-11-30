-- Prove2me | Theorems.hex_5c.hex_f6.Thm_GlobalTheory_HCXi_ConeZero_continuous_sqLen
-- name    : GlobalTheory.HCXi.ConeZero.continuous_sqLen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T04:33:30.367166+00:00
-- url     : https://prove2.me/theorems/5cf639e6-2e2f-5d58-9405-64512382096a
-- title:
--   Cone Zero: continuous sq Len
-- statement:
--   The Cone Zero construction uses the continuous sq Len property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsConeMeasure.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsConeMeasure.lean#L18-L20

import Mathlib
import Definitions.hex_16.hex_77.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsKMeas
import Definitions.hex_67.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_LintegralGaussianHyperboloidFiberStatement
import Definitions.hex_07.hex_33.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsConeMeasure
import Theorems.hex_d7.hex_52.Thm_GlobalTheory_HCXi_ConeSlice_continuous_sqLen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 GlobalTheory.HCXi
open scoped ENNReal ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.HCXi GlobalTheory.HCXi.ConeZero

theorem GlobalTheory.HCXi.ConeZero.continuous_sqLen (n : ℕ) : Continuous (sqLen : (Fin n → ℂ) → ℝ) := by sorry
