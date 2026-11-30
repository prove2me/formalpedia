-- Prove2me | Theorems.hex_d3.hex_a0.Thm_GlobalTheory_FibreCharpoly_charpoly_lsmul_eq_pow
-- name    : GlobalTheory.FibreCharpoly.charpoly_lsmul_eq_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:35:25.058462+00:00
-- url     : https://prove2.me/theorems/d3a0a453-e5c0-5bab-afc4-34ab5b0735fc
-- title:
--   Fibre Charpoly: charpoly lsmul eq pow
-- statement:
--   The Fibre Charpoly construction uses the charpoly lsmul eq pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharmatrixBlockDiagonal.lean#L22-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharmatrixBlockDiagonal.lean#L22-L40

import Mathlib
import Definitions.hex_82.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TensorProductAction
import Definitions.hex_9c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharmatrixBlockDiagonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.FibreCharpoly

theorem GlobalTheory.FibreCharpoly.charpoly_lsmul_eq_pow (Λ O T : Type) [CommRing Λ] [CommRing O] [Algebra Λ O]
    [Module.Free Λ O] [Module.Finite Λ O] [AddCommGroup T] [Module Λ T] [Module O T]
    [IsScalarTower Λ O T] [Module.Free Λ T] [Module.Finite Λ T] {N : ℕ}
    (b : Module.Basis (Fin N) O T) (a : O) :
    LinearMap.charpoly (Algebra.lsmul Λ Λ T a) =
      (LinearMap.charpoly (LinearMap.mulLeft Λ a)) ^ N := by sorry
