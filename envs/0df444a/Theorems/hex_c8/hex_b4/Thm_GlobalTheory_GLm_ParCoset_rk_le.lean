-- Prove2me | Theorems.hex_c8.hex_b4.Thm_GlobalTheory_GLm_ParCoset_rk_le
-- name    : GlobalTheory.GLm.ParCoset.rk_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:38:31.699744+00:00
-- url     : https://prove2.me/theorems/c8b414d5-68d8-5fd2-a71b-1b22478a2895
-- title:
--   Par Coset: rk le
-- statement:
--   The Par Coset construction uses the rk le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsShuffle.lean#L66-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsShuffle.lean#L66-L92

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_81.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsColReduced
import Definitions.hex_bf.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsShuffle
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
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.ParCoset
open GlobalTheory.FinGL Formalism.L2.DIV Finset
variable {g : ℕ} [Fact g.Prime] {n : ℕ}

theorem GlobalTheory.GLm.ParCoset.rk_le {a c : ℕ} {p q : Mt g n} (hp : InPar c p) (hq : InPar a q) (M : Mt g n) :
    rk a c (p * M * q) ≤ rk a c M := by sorry
