-- Prove2me | Theorems.hex_8e.hex_bb.Thm_GlobalTheory_SeeSaw_LiftModel_exists_sc
-- name    : GlobalTheory.SeeSaw.LiftModel.exists_sc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T17:11:55.17263+00:00
-- url     : https://prove2.me/theorems/8ebb184d-f19a-5b86-8925-6ad07f0a1066
-- title:
--   Lift Model: exists sc
-- statement:
--   The Lift Model construction uses the exists sc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/NotLineLatAtZero.lean#L131-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/NotLineLatAtZero.lean#L131-L137

import Mathlib
import Definitions.hex_f3.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LineLatAt
import Definitions.hex_03.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_NotLineLatAtZero
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.FinPl ValuativeRel
open scoped TensorProduct nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SeeSaw GlobalTheory.SeeSaw.LiftModel
variable {D : D7} {u : D.what₂.Word}
variable {a : XPart D u} {b : YPart a}

theorem GlobalTheory.SeeSaw.LiftModel.exists_sc {k : Type} [Field k] [ValuativeRel k] {ξ c : k} (hξ : valuation k ξ = 1) (hc : valuation k c = 1) (s : ℕ) :
    ∃ sc : ℕ → k, (∀ j, valuation k (sc j) = 1) ∧ (∀ j, sc (j + 1 + 1) = sc j * ξ) ∧ -(ξ * sc s) = c * ξ ^ ((s + 1 + 1) / 2) := by sorry
