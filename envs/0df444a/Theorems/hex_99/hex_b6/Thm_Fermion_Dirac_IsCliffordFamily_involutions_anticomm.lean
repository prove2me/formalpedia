-- Prove2me | Theorems.hex_99.hex_b6.Thm_Fermion_Dirac_IsCliffordFamily_involutions_anticomm
-- name    : Fermion.Dirac.IsCliffordFamily.involutions_anticomm
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T04:44:54.885218+00:00
-- url     : https://prove2.me/theorems/99b64a59-04e1-40ec-b25c-00decfbaae47
-- title:
--   Anticommutators under the temporal and spatial rescaling
-- statement:
--   Let $\gamma_0,\ldots,\gamma_3$ be any family of complex $n\times n$ matrices, with index $0$ temporal and $1,2,3$ spatial. For each index $\mu$, put $a_\mu=1$ if $\mu=0$ and $a_\mu=\mathrm{i}$ otherwise, where $\mathrm{i}^2=-1$. Write $A_\mu=a_\mu\gamma_\mu$. For all indices $\mu,\nu$,
--
--   $$
--   A_\mu A_\nu+A_\nu A_\mu=a_\mu a_\nu(\gamma_\mu\gamma_\nu+\gamma_\nu\gamma_\mu).
--   $$
--
--   This transfers the Clifford anticommutation relations to the rescaled family used in the size-two obstruction.
-- source:
--   https://github.com/leanprover-community/physlib/blob/ef0190f1b59a6504b8e4f7815a24fecbcce7f90c/PhyslibAlpha/Relativity/Fermions/Dirac/MinimalDimension.lean#L119-L123

import Definitions.hex_e1.hex_7c.Def_PhyslibAlpha_Relativity_Fermions_Dirac_MinimalDimension
import Definitions.hex_39.hex_d5.Def_PhyslibAlpha_Relativity_PauliMatrices_Anticommuting
import Definitions.hex_67.hex_b6.Def_Physlib_Mathematics_KroneckerDelta_Basic
import Definitions.hex_eb.hex_5f.Def_Physlib_Relativity_Fermions_Dirac_Basic
import Definitions.hex_e2.hex_ca.Def_Physlib_Relativity_Fermions_Dirac_GammaMatrices
import Definitions.hex_8a.hex_17.Def_Physlib_Relativity_Fermions_Weyl_DualRightHanded
import Definitions.hex_8a.hex_1b.Def_Physlib_Relativity_Fermions_Weyl_LeftHanded
import Definitions.hex_2d.hex_58.Def_Physlib_Relativity_LorentzGroup_Basic
import Definitions.hex_1f.hex_93.Def_Physlib_Relativity_MinkowskiMatrix
import Definitions.hex_63.hex_d7.Def_Physlib_Relativity_PauliMatrices_Basic
import Definitions.hex_10.hex_92.Def_Physlib_Relativity_PauliMatrices_SelfAdjoint
import Definitions.hex_1b.hex_08.Def_Physlib_Relativity_Tensors_Basic
import Definitions.hex_9a.hex_96.Def_Physlib_Relativity_Tensors_ComponentIdx_Basic
import Definitions.hex_cc.hex_8a.Def_Physlib_Relativity_Tensors_ComponentIdx_Contraction
import Definitions.hex_56.hex_ae.Def_Physlib_Relativity_Tensors_ComponentIdx_Product
import Definitions.hex_f1.hex_82.Def_Physlib_Relativity_Tensors_ComponentIdx_Single
import Definitions.hex_b4.hex_c7.Def_Physlib_Relativity_Tensors_Constructors
import Definitions.hex_9c.hex_21.Def_Physlib_Relativity_Tensors_Contraction_Basic
import Definitions.hex_2f.hex_e6.Def_Physlib_Relativity_Tensors_Contraction_Basis
import Definitions.hex_26.hex_42.Def_Physlib_Relativity_Tensors_Contraction_Pure
import Definitions.hex_bc.hex_e9.Def_Physlib_Relativity_Tensors_Contraction_SuccSuccAbove
import Definitions.hex_a0.hex_70.Def_Physlib_Relativity_Tensors_MetricTensor
import Definitions.hex_47.hex_88.Def_Physlib_Relativity_Tensors_Product
import Definitions.hex_d6.hex_96.Def_Physlib_Relativity_Tensors_RealTensor_Basic
import Definitions.hex_73.hex_3b.Def_Physlib_Relativity_Tensors_RealTensor_Matrix_Pre
import Definitions.hex_51.hex_4e.Def_Physlib_Relativity_Tensors_RealTensor_Metrics_Basic
import Definitions.hex_18.hex_8d.Def_Physlib_Relativity_Tensors_RealTensor_Metrics_Pre
import Definitions.hex_a8.hex_79.Def_Physlib_Relativity_Tensors_RealTensor_Units_Pre
import Definitions.hex_24.hex_d4.Def_Physlib_Relativity_Tensors_RealTensor_Vector_Basic
import Definitions.hex_80.hex_ff.Def_Physlib_Relativity_Tensors_RealTensor_Vector_MinkowskiProduct
import Definitions.hex_0d.hex_83.Def_Physlib_Relativity_Tensors_RealTensor_Vector_Pre_Basic
import Definitions.hex_9f.hex_89.Def_Physlib_Relativity_Tensors_RealTensor_Vector_Pre_Contraction
import Definitions.hex_80.hex_2d.Def_Physlib_Relativity_Tensors_RealTensor_Vector_Pre_Modules
import Definitions.hex_f2.hex_8e.Def_Physlib_Relativity_Tensors_RealTensor_Vector_Tensorial
import Definitions.hex_6d.hex_d7.Def_Physlib_Relativity_Tensors_Reindexing
import Definitions.hex_f1.hex_c0.Def_Physlib_Relativity_Tensors_TensorSpecies_Basic
import Definitions.hex_ea.hex_66.Def_Physlib_Relativity_Tensors_TensorSpecies_DualBasis
import Definitions.hex_b5.hex_2f.Def_Physlib_Relativity_Tensors_Tensorial
import Lean.Elab.Command
import Lean.Exception
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Real.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.LinearAlgebra.SesquilinearForm.Star
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.Tactic.Cases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.Matrix

/-
Copyright (c) 2026 Eduardo Nava-Hernandez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernandez
-/

/-!

# The gamma matrices need four dimensions

## i. Overview

A Clifford family is a choice of `n × n` complex matrices `γ^μ`, one for each Lorentz index,
with `γ^μ γ^ν + γ^ν γ^μ = 2 η^{μν} 1`. Dirac (1928) found one with `n = 4`, and no smaller
size works. Each `γ^μ` squares to `± 1`, so it is invertible, and `γ^0 γ^1 = -γ^1 γ^0` forces
`det (γ^0 γ^1) = (-1)ⁿ det (γ^0 γ^1)`: the size is even. Size two is excluded by the three
Pauli matrices: `γ^0, i γ^1, i γ^2, i γ^3` would be four anticommuting `2 × 2` involutions, and
`2 × 2` holds at most three. The Dirac endomorphisms `gamma` of Physlib, written as `4 × 4`
matrices, attain the bound.

## ii. Key results

- `IsCliffordFamily` : the relation `γ^μ γ^ν + γ^ν γ^μ = 2 η^{μν} 1`.
- `IsCliffordFamily.even` : a Clifford family has even size.
- `IsCliffordFamily.ne_two` : there are no `2 × 2` Clifford families.
- `IsCliffordFamily.four_le` : a nonempty Clifford family has size at least four.
- `isCliffordFamily_gamma` : the Dirac gamma matrices are a Clifford family.
- `isLeast_size_isCliffordFamily` : the smallest size of a Clifford family is four.

## iii. Table of contents

- A. Clifford families
- B. The size is even
- C. Size two is excluded
- D. Dirac's matrices attain the bound

## iv. References

* P. A. M. Dirac, *The quantum theory of the electron*, Proc. R. Soc. London A 117 (1928)
  610–624.

-/

open Fermion

open Fermion.Dirac

open Matrix Complex

/-!

## A. Clifford families

-/

open Fermion.Dirac.IsCliffordFamily

variable {n : ℕ} {γ : Fin 1 ⊕ Fin 3 → Matrix (Fin n) (Fin n) ℂ} (hγ : IsCliffordFamily γ)

include hγ

/-!

## B. The size is even

-/

/-!

## C. Size two is excluded

-/

omit hγ

theorem Fermion.Dirac.IsCliffordFamily.involutions_anticomm (μ ν : Fin 1 ⊕ Fin 3) :
    involutions γ μ * involutions γ ν + involutions γ ν * involutions γ μ =
      (Sum.elim (fun _ => (1 : ℂ)) (fun _ => I) μ * Sum.elim (fun _ => (1 : ℂ)) (fun _ => I) ν) •
        (γ μ * γ ν + γ ν * γ μ) := by sorry
