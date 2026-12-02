-- Prove2me | Theorems.hex_56.hex_ef.Thm_Formalism_IndefR_Tow_SobPf_Chart_oneProd_mem
-- name    : Formalism.IndefR.Tow.SobPf.Chart.oneProd_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:51:05.985713+00:00
-- url     : https://prove2.me/theorems/56efcb47-74a3-5d5f-9125-ee33dff2626e
-- title:
--   Chart: one Prod mem
-- statement:
--   The Chart construction uses the one Prod mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/HasStrictFDerivAtOneProd.lean#L25-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/HasStrictFDerivAtOneProd.lean#L25-L39

import Definitions.hex_c8.hex_a8.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_HasStrictFDerivAtCay
import Definitions.hex_c0.hex_61.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_HasStrictFDerivAtOneProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
open Formalism Formalism.IndefR Formalism.IndefR.Tow Formalism.IndefR.Tow.SobPf
open Formalism.IndefR.Tow.SobPf.Chart
attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}

theorem Formalism.IndefR.Tow.SobPf.Chart.oneProd_mem (G : Matrix (Fin n) (Fin n) ℂ) :
    ∀ {d : ℕ} (Y : Fin d → Matrix (Fin n) (Fin n) ℂ), (∀ i, Y i ∈ lieG G) → ∀ t : Fin d → ℝ,
      oneProd Y t ∈ Formalism.QuantumDeterminants.UH G := by sorry
