-- Prove2me | Theorems.hex_6b.hex_1e.Thm_PositivityTheory_RL_Up_heis_smul
-- name    : PositivityTheory.RL.Up.heis_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:02:29.602699+00:00
-- url     : https://prove2.me/theorems/6b1eb3f9-f233-53c4-ad29-82e38987eba6
-- title:
--   Up: heis smul
-- statement:
--   The Up construction uses the heis smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLLieH.lean#L142-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLLieH.lean#L142-L150

import Mathlib
import Definitions.hex_94.hex_1e.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFock
import Definitions.hex_00.hex_82.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLines
import Definitions.hex_52.hex_55.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical Real
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift Complex MvPolynomial
open PositivityTheory PositivityTheory.RL PositivityTheory.RL.Up
variable {P Q R S : ℕ}

theorem PositivityTheory.RL.Up.heis_smul (z : ℂ) (c : Matrix (Ix P Q) (Ix R S) ℂ) : heisOp (z • c) = ((Real.sqrt (2 * π) : ℝ) : ℂ) •
    (z • (∑ l : Ln P Q R S, c l.1 l.2 • raiB l) - star z • ∑ l : Ln P Q R S,
      (((eps l.1 * eps l.2 : ℝ) : ℂ) * star (c l.1 l.2)) • lowB l) := by sorry
