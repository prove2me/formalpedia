-- Prove2me | Theorems.hex_b5.hex_a7.Thm_HansenPedersen_cfcR_star_mul_self_intertwine
-- name    : HansenPedersen.cfcR_star_mul_self_intertwine
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:56:47.131715+00:00
-- url     : https://prove2.me/theorems/b5a7fd79-22f0-562f-8af4-1817046e370b
-- title:
--   Hansen Pedersen: cfc R star mul self intertwine
-- statement:
--   **Lemma 5.1.6 (2)**: intertwining identity `A f(A* A) = f(AA*) A`.
--   Source: Hiai–Yanagi, Lemma 5.1.6.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/UnitaryBlockMatrix.lean#L132-L175
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/UnitaryBlockMatrix.lean#L132-L175

import Definitions.hex_ce.hex_a2.Def_Quantum_TraceInequality_BasicTheorems
import Definitions.hex_94.hex_4f.Def_Quantum_TraceInequality_Basic
import Definitions.hex_42.hex_c1.Def_Quantum_TraceInequality_Core
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
import Definitions.hex_13.hex_9d.Def_Quantum_TraceInequality_UnitaryBlockMatrix
set_option autoImplicit true
open HansenPedersen
universe u
open CFC MeasureTheory
open scoped Topology
open Filter
variable {ℋ : Type u}
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable [ContinuousFunctionalCalculus ℝ (L ℋ) IsSelfAdjoint] [Nontrivial (L ℋ)]
open Internal

theorem HansenPedersen.cfcR_star_mul_self_intertwine :
    ∀ {A : L ℋ} {f : ℝ → ℝ},
      ContinuousOn f (Set.Icc (0 : ℝ) (‖A‖ ^ 2)) →
      A * cfcR (ℋ := ℋ) f ((star A) * A) = cfcR (ℋ := ℋ) f (A * star A) * A := by sorry
