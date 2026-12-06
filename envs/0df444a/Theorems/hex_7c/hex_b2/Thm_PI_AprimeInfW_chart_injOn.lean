-- Prove2me | Theorems.hex_7c.hex_b2.Thm_PI_AprimeInfW_chart_injOn
-- name    : PI.AprimeInfW.chart_injOn
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:01:09.03053+00:00
-- url     : https://prove2.me/theorems/7cb2fe63-cb2f-55ef-a44c-ba5dfd5046fb
-- title:
--   Aprime Inf W: chart inj On
-- statement:
--   The Aprime Inf W construction uses the chart inj On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/PlaceV.lean#L186-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/PlaceV.lean#L186-L236

import Mathlib
import Definitions.hex_75.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PlaceCh
import Definitions.hex_09.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PsiInv
import Definitions.hex_5e.hex_2e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PlaceV
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open MeasureTheory Topology Filter Metric Set Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
open scoped Matrix
variable {n : ℕ}

theorem PI.AprimeInfW.chart_injOn {α β : Type} [Fintype α] [Fintype β] (ε : Fin n → Bool) (S : Finset (Fin n))
    (L₀ : EuclideanSpace ℝ α →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ) (L₁ : EuclideanSpace ℝ β →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (h3 : ∀ z, InCompl ε S (L₀ z)) (h4 : ∀ z, frob (L₀ z) = ‖z‖ ^ 2)
    (h7 : ∀ z, InBlock ε S (L₁ z)) (h8 : ∀ z, frob (L₁ z) = ‖z‖ ^ 2) :
    ∃ r : ℝ, 0 < r ∧ Set.InjOn (fun z : EuclideanSpace ℝ α × EuclideanSpace ℝ β =>
      expU ε (L₀ z.1) * expU ε (L₁ z.2)) (ball 0 r) := by sorry
