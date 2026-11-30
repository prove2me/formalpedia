-- Prove2me | Theorems.hex_64.hex_ee.Thm_GlobalTheory_GLm_Shuffle_block_of_eq
-- name    : GlobalTheory.GLm.Shuffle.block_of_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:39:41.847153+00:00
-- url     : https://prove2.me/theorems/64ee18bf-2ec8-514c-b71d-542f30576d6f
-- title:
--   Shuffle: block of eq
-- statement:
--   The Shuffle construction uses the block of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsUniqueShuffle.lean#L38-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsUniqueShuffle.lean#L38-L54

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

theorem GlobalTheory.GLm.Shuffle.block_of_eq {a : ℕ} {σ σ' : Equiv.Perm (Fin n)} {u u' p p' : Gn g n} (hu : IsUniUp (u : Mt g n))
    (hu' : IsUniUp (u' : Mt g n)) (hp : InPar a (p : Mt g n)) (hp' : InPar a (p' : Mt g n))
    (h : u * pm g σ * p = u' * pm g σ' * p') (r : Fin n) (hr : (σ.symm r : ℕ) < a) : (σ'.symm r : ℕ) < a := by sorry
