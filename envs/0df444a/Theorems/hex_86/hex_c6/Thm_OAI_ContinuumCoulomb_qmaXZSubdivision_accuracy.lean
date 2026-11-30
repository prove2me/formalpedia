-- Prove2me | Theorems.hex_86.hex_c6.Thm_OAI_ContinuumCoulomb_qmaXZSubdivision_accuracy
-- name    : OAI.ContinuumCoulomb.qmaXZSubdivision_accuracy
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-10-31T19:53:42.735161+00:00
-- url     : https://prove2.me/theorems/86c608e2-c4be-4c0e-a18e-5db2811a6712
-- title:
--   OAI.ContinuumCoulomb.qmaXZSubdivision_accuracy: intermediate lemma from OpenAI, QMA-hardness of continuum Coulomb energy (result family 275)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.ContinuumCoulomb.binary_coulomb_qmaHard` and `OAI.ContinuumCoulomb.unit_coulomb_qmaHard`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *QMA-hardness of continuum Coulomb energy (result family 275)*, OpenAI Math Release, September 24, 2026, result family 275, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.ContinuumCoulomb.qmaXZSubdivision_accuracy` of [lean/OAI/MathematicalPhysics/ContinuumCoulomb/Quantum/QuantumYYReduction.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/MathematicalPhysics/ContinuumCoulomb/Quantum/QuantumYYReduction.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.ContinuumCoulomb`, with `open Matrix`, `open scoped BigOperators Classical`):
--
--   ```lean
--   theorem qmaXZSubdivision_accuracy (a b : κ → ι → Fin 4) (J : κ → ℝ)
--       (hab : ∀ e, qmaPauliWord (a e)*qmaPauliWord (b e) =
--         qmaPauliWord (b e)*qmaPauliWord (a e)) {N : ℝ} (hN : 1 ≤ N) :
--       let R := 8*(qmaThirdBudget 0 J)^4*N
--       |MediatorGraph.normalizedBottom (∑ p : κ × Fin 4,
--         (qmaXZSubdivisionWeight R (J p.1) p.2 : ℂ) •
--           qmaPauliWord (qmaXZSubdivisionWord (a p.1) (b p.1) p.1 p.2)) -
--         MediatorGraph.normalizedBottom (∑ e, (J e:ℂ) •
--           (qmaPauliWord (a e)*qmaPauliWord (b e)))| ≤ 1/N
--   ```
--
--   **Definitions.** The statement is written with `OAI.ContinuumCoulomb.MediatorGraph.normalizedBottom` (definitions bundle `OAIQ092A001` of this split); `OAI.ContinuumCoulomb.qmaPauliWord` and `OAI.ContinuumCoulomb.qmaXZSubdivisionWord` (definitions bundle `OAIQ092A002` of this split); `OAI.ContinuumCoulomb.qmaThirdBudget` and `OAI.ContinuumCoulomb.qmaXZSubdivisionWeight` (definitions bundle `OAIQ092A003` of this split).
--
--   **Used by.** The proof of `OAI.ContinuumCoulomb.QuantumPaddedLabelProgram.history_accuracy` of this split imports it.
-- source:
--   OpenAI, QMA-hardness of continuum Coulomb energy (result family 275), OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 275; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/Continuum-Coulomb-hardness-with-binary-nuclear-charges-September-24-2026/Continuum-Coulomb-hardness-with-binary-nuclear-charges-September-24-2026.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/MathematicalPhysics/ContinuumCoulomb/Quantum/QuantumYYReduction.lean (declaration OAI.ContinuumCoulomb.qmaXZSubdivision_accuracy)

import Mathlib
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.EReal.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Nat.Size
import Mathlib.Data.Rat.Floor
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Set
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.Fin.Basic
import Mathlib.Order.UpperLower.Basic
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Order.Compact
import Definitions.hex_b1.hex_a2.Def_OAIQ092A001
import Definitions.hex_98.hex_ae.Def_OAIQ092A002
import Definitions.hex_73.hex_ff.Def_OAIQ092A003

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace ContinuumCoulomb
open Matrix
open scoped BigOperators Classical
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem qmaXZSubdivision_accuracy (a b : κ → ι → Fin 4) (J : κ → ℝ)
    (hab : ∀ e, qmaPauliWord (a e)*qmaPauliWord (b e) =
      qmaPauliWord (b e)*qmaPauliWord (a e)) {N : ℝ} (hN : 1 ≤ N) :
    let R := 8*(qmaThirdBudget 0 J)^4*N
    |MediatorGraph.normalizedBottom (∑ p : κ × Fin 4,
      (qmaXZSubdivisionWeight R (J p.1) p.2 : ℂ) •
        qmaPauliWord (qmaXZSubdivisionWord (a p.1) (b p.1) p.1 p.2)) -
      MediatorGraph.normalizedBottom (∑ e, (J e:ℂ) •
        (qmaPauliWord (a e)*qmaPauliWord (b e)))| ≤ 1/N := by
  sorry

end ContinuumCoulomb

end

end OAI
end
