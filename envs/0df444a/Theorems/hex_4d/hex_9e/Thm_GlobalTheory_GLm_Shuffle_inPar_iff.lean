-- Prove2me | Theorems.hex_4d.hex_9e.Thm_GlobalTheory_GLm_Shuffle_inPar_iff
-- name    : GlobalTheory.GLm.Shuffle.inPar_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:48:13.544802+00:00
-- url     : https://prove2.me/theorems/4d9e37a0-1215-4e73-b915-96e26dc0b6fa
-- title:
--   Shuffle: in Par iff
-- statement:
--   The Shuffle construction uses the in Par iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsUniqueShuffle.lean#L28-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsUniqueShuffle.lean#L28-L36

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_81.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsColReduced
import Definitions.hex_a0.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueShuffle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm Formalism.L2.DIV GlobalTheory.FinGL.Bruhat
open scoped Classical
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.Shuffle
variable {g : ℕ} [Fact g.Prime] {n : ℕ}

theorem GlobalTheory.GLm.Shuffle.inPar_iff (a : ℕ) (p : Gn g n) :
    InPar a (p : Mt g n) ↔ p ∈ blockTri (κ := ZMod g) (fun i : Fin n => if (i : ℕ) < a then 0 else 1 : Fin n → ℕ) := by sorry
