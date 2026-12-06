-- Prove2me | Theorems.hex_7a.hex_c7.Thm_GlobalTheory_QuantumMinorCharts_chart_lieD
-- name    : GlobalTheory.QuantumMinorCharts.chart_lieD
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T20:46:34.013019+00:00
-- url     : https://prove2.me/theorems/7ac753ea-80c2-50bd-a905-aa8e39f6b35c
-- title:
--   Quantum Minor Charts: chart lie D
-- statement:
--   The Quantum Minor Charts construction uses the chart lie D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommuteOfMemZalg.lean#L320-L329
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommuteOfMemZalg.lean#L320-L329

import Mathlib
import Definitions.hex_27.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CoreFinite
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_b9.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommuteOfMemZalg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.QuantumMinorCharts
open Equiv Formalism.REAL
open GlobalTheory.CuspRep NumberField
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.QuantumMinorCharts.chart_lieD (φ : Sm E a) (g : GA E a) (Y : Lie E a) {x : Lie E a} (hx : IsUnit (Matrix.of x)) :
    chart (lieD Y φ.1) g x = fderiv ℝ (chart φ.1 g) x (rmul Y x) := by sorry
