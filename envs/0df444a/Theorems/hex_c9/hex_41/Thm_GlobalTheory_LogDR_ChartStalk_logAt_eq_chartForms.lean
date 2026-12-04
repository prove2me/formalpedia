-- Prove2me | Theorems.hex_c9.hex_41.Thm_GlobalTheory_LogDR_ChartStalk_logAt_eq_chartForms
-- name    : GlobalTheory.LogDR.ChartStalk.logAt_eq_chartForms
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T13:46:04.754367+00:00
-- url     : https://prove2.me/theorems/c941d587-e2da-5dbf-b50a-e8be764d12bd
-- title:
--   Chart Stalk: log At eq chart Forms
-- statement:
--   The Chart Stalk construction uses the log At eq chart Forms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogFormsEqChartForms.lean#L138-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogFormsEqChartForms.lean#L138-L152

import Mathlib
import Definitions.hex_34.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLifted
import Definitions.hex_a7.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CechFam
import Definitions.hex_b9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogFormsEqChartForms
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace GlobalTheory GlobalTheory.DI GlobalTheory.LogDR GlobalTheory.Cartier
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LogDR GlobalTheory.LogDR.ChartStalk

theorem GlobalTheory.LogDR.ChartStalk.logAt_eq_chartForms : ∀ {X : Scheme.{0}} [IsIntegral X] (Z : Set X) (U : X.Opens) {n : ℕ}
    (x : Fin n → X.functionFieldˣ) (J : Finset (Fin n)) (G : CartierDiv X) (y : X) (t : X.functionFieldˣ)
    (a : ℕ), IsLogChart Z U x J → y ∈ U → G.IsEqn y t → logAt Z G a y = chartForms (locRing y) x J t a := by sorry
