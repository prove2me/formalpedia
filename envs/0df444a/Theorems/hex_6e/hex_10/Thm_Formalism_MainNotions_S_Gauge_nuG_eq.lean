-- Prove2me | Theorems.hex_6e.hex_10.Thm_Formalism_MainNotions_S_Gauge_nuG_eq
-- name    : Formalism.MainNotions.S.Gauge.nuG_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T05:34:53.295639+00:00
-- url     : https://prove2.me/theorems/6e107c66-177a-4e86-9311-72e1e156283c
-- title:
--   Gauge: nu G eq
-- statement:
--   The Gauge construction uses the nu G eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SGaugeDensG.lean#L57-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SGaugeDensG.lean#L57-L68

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

theorem Formalism.MainNotions.S.Gauge.nuG_eq (hL : LocInv ε s) (hVW : V ⊆ expC ε '' Metric.ball 0 s)
    (hD : ∀ i, MeasurableSet (D i)) (hdisj : Pairwise (Disjoint on D)) (hcov : ⋃ i, D i = univ)
    (hDV : ∀ i, D i ⊆ (fun h => xs i * h) '' V) (y : Formalism.REAL.UJ ε) {A : Set (Formalism.REAL.UJ ε)} (hA : MeasurableSet A)
    (hAy : A ⊆ (fun h => y * h) '' (expC ε '' Metric.ball 0 s)) :
    nuG ε s xs D A = (lamM ε s).map (fun h => y * h) A := by sorry
