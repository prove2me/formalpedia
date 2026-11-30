-- Prove2me | Theorems.hex_75.hex_5e.Thm_Formalism_MainNotions_S_Gauge_nuG_leftInv
-- name    : Formalism.MainNotions.S.Gauge.nuG_leftInv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:58:28.849824+00:00
-- url     : https://prove2.me/theorems/755e4f28-9db2-5ee6-a3fe-11a935a3acd8
-- title:
--   Gauge: nu G left Inv
-- statement:
--   The Gauge construction uses the nu G left Inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SGaugeDensG.lean#L70-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SGaugeDensG.lean#L70-L106

import Definitions.hex_1e.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensB
import Definitions.hex_90.hex_e5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Set Function
open scoped ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
variable {n : ℕ}
variable {ε : Fin n → Bool}
variable {s : ℝ} {xs : ℕ → Formalism.REAL.UJ ε} {D : ℕ → Set (Formalism.REAL.UJ ε)} {V : Set (Formalism.REAL.UJ ε)}

theorem Formalism.MainNotions.S.Gauge.nuG_leftInv (hL : LocInv ε s) (hVW : V ⊆ expC ε '' Metric.ball 0 s)
    (hD : ∀ i, MeasurableSet (D i)) (hdisj : Pairwise (Disjoint on D)) (hcov : ⋃ i, D i = univ)
    (hDV : ∀ i, D i ⊆ (fun h => xs i * h) '' V) (g : Formalism.REAL.UJ ε) :
    (nuG ε s xs D).map (fun h => g * h) = nuG ε s xs D := by sorry
