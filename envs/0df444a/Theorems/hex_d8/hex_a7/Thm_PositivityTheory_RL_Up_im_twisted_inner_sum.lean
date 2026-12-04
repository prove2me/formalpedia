-- Prove2me | Theorems.hex_d8.hex_a7.Thm_PositivityTheory_RL_Up_im_twisted_inner_sum
-- name    : PositivityTheory.RL.Up.im_twisted_inner_sum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:58:25.724511+00:00
-- url     : https://prove2.me/theorems/d8a7c255-f79c-5a47-a5a3-64370533af52
-- title:
--   Up: im twisted inner sum
-- statement:
--   The Up construction uses the im twisted inner sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLLieH.lean#L108-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLLieH.lean#L108-L112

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

theorem PositivityTheory.RL.Up.im_twisted_inner_sum (c c' : Matrix (Ix P Q) (Ix R S) ℂ) : (∑ l, Fock.tw1 c l * star (Fock.tw1 c' l)).im =
    ∑ l : Ln P Q R S, eps l.1 * eps l.2 * (c l.1 l.2 * star (c' l.1 l.2)).im := by sorry
