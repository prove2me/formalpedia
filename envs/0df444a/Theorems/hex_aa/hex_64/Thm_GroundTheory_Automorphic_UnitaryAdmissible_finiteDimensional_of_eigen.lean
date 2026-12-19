-- Prove2me | Theorems.hex_aa.hex_64.Thm_GroundTheory_Automorphic_UnitaryAdmissible_finiteDimensional_of_eigen
-- name    : GroundTheory.Automorphic.UnitaryAdmissible.finiteDimensional_of_eigen
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:42:48.370858+00:00
-- url     : https://prove2.me/theorems/aa640cea-8ff2-52eb-976a-353cb7eaef11
-- title:
--   Unitary Admissible: finite Dimensional of eigen
-- statement:
--   The Unitary Admissible construction uses the finite Dimensional of eigen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/UnitaryAdmissible/CuspFinite.lean#L89-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/UnitaryAdmissible/CuspFinite.lean#L89-L165

import Mathlib
import Definitions.hex_7b.hex_9a.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspCentral
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_b4.hex_b2.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsMeasure
import Definitions.hex_34.hex_fd.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableConv
import Definitions.hex_ba.hex_d0.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableLaplacian
import Definitions.hex_76.hex_75.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspFinite
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.UnitaryAdmissible
open MeasureTheory Filter Topology NumberField AutomorphicForm CuspidalSpectrum Reduction RightCosetSpace
open scoped NumberField.AdeleRing
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => Reduction.rationalGLOne K n

theorem GroundTheory.Automorphic.UnitaryAdmissible.finiteDimensional_of_eigen {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ (isExpLieAlgebra K n).lieSubalgebra) (P : Polynomial ℂ) (hP : P.Monic)
    (hPd : 0 < P.natDegree) (c : ℂ) (U : Subgroup (AdelicGLn.integralFiniteGL K n))
    (hU : IsOpen (U : Set (AdelicGLn.integralFiniteGL K n))) (S : Submodule ℂ (cuspForms K n))
    (hS : ∀ φ ∈ S, Polynomial.aeval (uActionCusp K n (laplacianU K n b)) P φ = 0 ∧
      lieActionCusp K n (centralZ K n) φ = c • φ ∧
      ∀ u ∈ U, finRepCusp K n (u : AdelicGLn.FiniteAdelicGL K n) φ = φ) :
    FiniteDimensional ℂ S := by sorry
