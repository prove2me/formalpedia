-- Prove2me | Theorems.hex_c0.hex_0c.Thm_PositivityTheory_ThKF0_Grow_schr_emb
-- name    : PositivityTheory.ThKF0.Grow.schr_emb
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:42:43.52867+00:00
-- url     : https://prove2.me/theorems/c00c0383-1fa6-5429-b115-3b71a3f54f00
-- title:
--   Grow: schr emb
-- statement:
--   The Grow construction uses the schr emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/ContinuousOfMem.lean#L146-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/ContinuousOfMem.lean#L146-L152

import Definitions.hex_b9.hex_83.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowLine
import Definitions.hex_3d.hex_91.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowSplit
import Definitions.hex_2c.hex_1a.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ContinuousOfMem
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Grow
open scoped Matrix NNReal ENNReal Classical SchwartzMap LineDeriv
open NumberField IsDedekindDomain MeasureTheory Filter Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open PositivityTheory.ThKF0.Split
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem PositivityTheory.ThKF0.Grow.schr_emb {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ) (w : V F κ × V F κ) (f : SInf F κ) (g : (κ → Af F) → ℂ)
    (x : κ → AF F) (t : ℝ) : schr ψ (emb (t • w)) (pureA F f g) x =
      lineFn f w.1 (linForm w.2) (qc w) (fun i => evI F (x i)) t * g (fun i => (x i).2) := by sorry
