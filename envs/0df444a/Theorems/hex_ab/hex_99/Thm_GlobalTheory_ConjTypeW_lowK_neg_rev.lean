-- Prove2me | Theorems.hex_ab.hex_99.Thm_GlobalTheory_ConjTypeW_lowK_neg_rev
-- name    : GlobalTheory.ConjTypeW.lowK_neg_rev
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:33:52.755524+00:00
-- url     : https://prove2.me/theorems/ab992cb8-b987-55b1-a80a-bf8b7421705d
-- title:
--   Conj Type W: low K neg rev
-- statement:
--   The Conj Type W construction uses the low K neg rev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsHCTypeWConj.lean#L48-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsHCTypeWConj.lean#L48-L53

import Mathlib
import Definitions.hex_f6.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LinMulti
import Definitions.hex_45.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsHCTypeWConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.MainNotions.S GlobalTheory.Ell
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.ConjTypeW
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {k : ℕ}

theorem GlobalTheory.ConjTypeW.lowK_neg_rev (u : Fin k → ℝ) :
    Formalism.QuantumDeterminants.lowK (allPos k) (fun i => -u (Fin.rev i)) = fun a => -Formalism.QuantumDeterminants.lowK (allPos k) u (Fin.rev a) := by sorry
