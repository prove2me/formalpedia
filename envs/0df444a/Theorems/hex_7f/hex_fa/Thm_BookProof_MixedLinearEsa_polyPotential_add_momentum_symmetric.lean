-- Prove2me | Theorems.hex_7f.hex_fa.Thm_BookProof_MixedLinearEsa_polyPotential_add_momentum_symmetric
-- name    : BookProof.MixedLinearEsa.polyPotential_add_momentum_symmetric
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-09T13:08:23.459978+00:00
-- url     : https://prove2.me/theorems/7ffa1191-b567-494c-964d-cf341cd65f3b
-- title:
--   `BookProof.MixedLinearEsa.polyPotential_add_momentum_symmetric` (c : ℕ → ℝ) (n : ℕ) (m : V) : SymmetricOn (schwartzDomain V) (opL2 (potMomOp (polyPotential c n m) m))
-- statement:
--   Prove the following Lean 4 theorem from `ChapterMixedLinearEsa`.
--
--   `BookProof.MixedLinearEsa.polyPotential_add_momentum_symmetric` (c : ℕ → ℝ) (n : ℕ) (m : V) : SymmetricOn (schwartzDomain V) (opL2 (potMomOp (polyPotential c n m) m))
--
--   Formalization note: Lean 4 identifier `BookProof.MixedLinearEsa.polyPotential_add_momentum_symmetric`.

-- Generated from ChapterMixedLinearEsa.lean — theorem BookProof.MixedLinearEsa.polyPotential_add_momentum_symmetric
import Definitions.hex_50.hex_09.Def_ChapterFourierMultiplierEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Mathlib
import Definitions.hex_66.hex_3b.Def_ChapterMixedLinearEsa
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_56.hex_08.Def_ChapterStrichartzWave
open BookProof.StrichartzWave
open BookProof.MixedLinearEsa



open MeasureTheory SchwartzMap FourierTransform ComplexInnerProductSpace LineDeriv
open BookProof.StrichartzWave BookProof.FourierMultiplierEsa BookProof.FarisLavine

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem BookProof.MixedLinearEsa.polyPotential_add_momentum_symmetric (c : ℕ → ℝ) (n : ℕ) (m : V) :
    SymmetricOn (schwartzDomain V) (opL2 (potMomOp (polyPotential c n m) m)) := by sorry
