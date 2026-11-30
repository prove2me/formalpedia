-- Prove2me | Theorems.hex_d3.hex_f7.Thm_Formalism_MainNotions_S_Gauge_cdGauge_of_parts
-- name    : Formalism.MainNotions.S.Gauge.cdGauge_of_parts
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:38:56.980679+00:00
-- url     : https://prove2.me/theorems/d3f73685-68e3-531c-a103-235be9a126a4
-- title:
--   Gauge: cd Gauge of parts
-- statement:
--   The Gauge construction uses the cd Gauge of parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SGaugeCdPfA.lean#L57-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SGaugeCdPfA.lean#L57-L93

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

theorem Formalism.MainNotions.S.Gauge.cdGauge_of_parts (D : Formalism.BasicNotions.D7) (hcd : Formalism.BasicNotions.cdScaleTie D)
    (hD : ∀ {m : ℕ} (ε : Fin m → Bool), L1BallDensity ε) (hM : ∀ {m : ℕ} (ε : Fin m → Bool), L1BallMeasurable ε)
    (hL : ∀ {m P Q : ℕ} (ε : Fin m → Bool) (e : Fin P ⊕ Fin Q ≃ Fin m), LamVol ε e)
    (hS : ∀ {m P Q : ℕ} (ε : Fin m → Bool) (e : Fin P ⊕ Fin Q ≃ Fin m), SetEq ε e)
    (hU : ∀ {m P Q : ℕ} (ε : Fin m → Bool) (e : Fin P ⊕ Fin Q ≃ Fin m), UpqIn ε e)
    (n : ℕ) (ε : Fin n → Bool) : CdGauge D n ε := by sorry
