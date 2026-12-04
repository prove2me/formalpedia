-- Prove2me | Theorems.hex_79.hex_84.Thm_GlobalTheory_Hk3_one_add_maximal_inv_int
-- name    : GlobalTheory.Hk3.one_add_maximal_inv_int
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:27:43.058618+00:00
-- url     : https://prove2.me/theorems/7984e4a7-1e5b-5351-91f3-08707cbd8c2a
-- title:
--   Hk3: one add maximal inv int
-- statement:
--   The Hk3 construction uses the one add maximal inv int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/OneAddMaximalMatrixIntegralInverse.lean#L9-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/OneAddMaximalMatrixIntegralInverse.lean#L9-L35

import Mathlib
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualOne
import Definitions.hex_83.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeModelVacuumTranslateClassesIndependent
import Definitions.hex_a0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_Gam0
import Definitions.hex_c5.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OneAddMaximalMatrixIntegralInverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.Hk3

theorem GlobalTheory.Hk3.one_add_maximal_inv_int (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))]
    (n : ℕ) (X : Matrix (Fin n) (Fin n) L) (hX : ∀ i j, Valued.v (X i j) < 1) :
    ∃ k : GL (Fin n) L, (k : Matrix (Fin n) (Fin n) L) = 1 + X ∧
      ∀ i j, ((k⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i j ∈ Formalism.UG.intL L := by sorry
