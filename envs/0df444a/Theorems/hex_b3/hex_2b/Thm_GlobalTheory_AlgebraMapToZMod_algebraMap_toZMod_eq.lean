-- Prove2me | Theorems.hex_b3.hex_2b.Thm_GlobalTheory_AlgebraMapToZMod_algebraMap_toZMod_eq
-- name    : GlobalTheory.AlgebraMapToZMod.algebraMap_toZMod_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T17:08:13.952498+00:00
-- url     : https://prove2.me/theorems/b32b91b4-c2d8-57dc-bc25-65a33caaf648
-- title:
--   Algebra Map To ZMod: algebra Map to ZMod eq
-- statement:
--   The Algebra Map To ZMod construction uses the algebra Map to ZMod eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AlgebraMapToZModEq.lean#L5-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AlgebraMapToZModEq.lean#L5-L22

import Mathlib
import Definitions.hex_8b.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraMapToZModEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.AlgebraMapToZMod

theorem GlobalTheory.AlgebraMapToZMod.algebraMap_toZMod_eq {l : ℕ} [inst : Fact (Nat.Prime l)] {R : Type} [inst_1 : Field R]
    [inst_2 : Algebra (ZMod l) R] (f : ℤ_[l] →+* R) (hf : f (l : ℤ_[l]) = 0) (x : ℤ_[l]) :
    algebraMap (ZMod l) R (PadicInt.toZMod x) = f x := by sorry
