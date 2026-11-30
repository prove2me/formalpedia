-- Prove2me | Theorems.hex_60.hex_d6.Thm_Formalism_MainNotions_S_Gauge_cd_density
-- name    : Formalism.MainNotions.S.Gauge.cd_density
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:38:56.878583+00:00
-- url     : https://prove2.me/theorems/60d66fb5-3424-5f16-aed0-257f2a81eebc
-- title:
--   Gauge: cd density
-- statement:
--   The Gauge construction uses the cd density property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SGaugeCdPfA.lean#L20-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SGaugeCdPfA.lean#L20-L35

import Definitions.hex_2b.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeCdPfB
import Definitions.hex_ef.hex_29.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeCdPfA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Gauge

theorem Formalism.MainNotions.S.Gauge.cd_density (D : Formalism.BasicNotions.D7) (hcd : Formalism.BasicNotions.cdScaleTie D) {n P Q : ℕ} (ε : Fin n → Bool)
    (e : Fin P ⊕ Fin Q ≃ Fin n) (h1 : ∀ i, ε (e (Sum.inl i)) = true) (h2 : ∀ j, ε (e (Sum.inr j)) = false)
    (hD : L1BallDensity ε) (hM : L1BallMeasurable ε) (hL : LamVol ε e) (hS : SetEq ε e)
    {c : ℝ≥0∞} (hc : Formalism.BasicNotions.OmegaDensity (D.cd.cd P Q) c) :
    c = (D.s.cdScale n ε : ℝ≥0∞) * ENNReal.ofReal (gaugeU ε) := by sorry
