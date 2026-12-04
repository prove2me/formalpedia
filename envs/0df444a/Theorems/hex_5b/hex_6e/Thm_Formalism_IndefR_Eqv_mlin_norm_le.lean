-- Prove2me | Theorems.hex_5b.hex_6e.Thm_Formalism_IndefR_Eqv_mlin_norm_le
-- name    : Formalism.IndefR.Eqv.mlin_norm_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:17:03.352162+00:00
-- url     : https://prove2.me/theorems/5b6e582e-794e-5f26-83a3-3a445d2ce286
-- title:
--   Eqv: mlin norm le
-- statement:
--   The Eqv construction uses the mlin norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/SobDer.lean#L17-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/SobDer.lean#L17-L30

import Definitions.hex_9a.hex_af.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_SobSympl
import Definitions.hex_a8.hex_57.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_SobPhase
import Definitions.hex_83.hex_b2.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_IterEqOfRange
import Definitions.hex_15.hex_70.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_SobDer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField
open scoped TensorProduct ContDiff
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {S T : HSp D} {k : ℕ}

theorem Formalism.IndefR.Eqv.mlin_norm_le {m : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin m => (Fin k → ℝ)) ℂ) :
    ‖M‖ ≤ ∑ l : Fin m → Fin k, ‖M (fun i => ev (l i))‖ := by sorry
