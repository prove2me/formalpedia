-- Prove2me | Theorems.hex_7c.hex_80.Thm_GlobalTheory_GLm_NonOpenCell_conj_apply
-- name    : GlobalTheory.GLm.NonOpenCell.conj_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T18:33:27.141009+00:00
-- url     : https://prove2.me/theorems/7c8065b0-f13c-541e-82b9-0f9070bdee31
-- title:
--   Non Open Cell: conj apply
-- statement:
--   The Non Open Cell construction uses the conj apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/WhittakerTermEqZero.lean#L26-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/WhittakerTermEqZero.lean#L26-L36

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_2d.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WhittakerTermEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.NonOpenCell
variable {g : ℕ} [Fact g.Prime] {n : ℕ}

theorem GlobalTheory.GLm.NonOpenCell.conj_apply (σ : Equiv.Perm (Fin n)) (x : Gn g n) (r c : Fin n) :
    (((pm g σ)⁻¹ * x * pm g σ : Gn g n) : Mt g n) r c = (x : Mt g n) (σ r) (σ c) := by sorry
