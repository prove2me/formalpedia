-- Prove2me | Theorems.hex_da.hex_41.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_dictLattice_diagonal_mul_84cd6f76fb39
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_dictLattice_diagonal_mul_84cd6f76fb39
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:29:49.076416+00:00
-- url     : https://prove2.me/theorems/da4147de-8978-5111-9a9c-1826836e3fc1
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume dict Lattice diagonal mul 84cd6f76fb39: P2 M Ground Theory Heights  Heights Finite Covolume dict Lattice diagonal mul 84cd6f76fb39
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume dict Lattice diagonal mul 84cd6f76fb39 construction uses the P2 M Ground Theory Heights  Heights Finite Covolume dict Lattice diagonal mul 84cd6f76fb39 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/RelIndexNeZeroAndLeOfNsmulMem.lean#L145-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/RelIndexNeZeroAndLeOfNsmulMem.lean#L145-L158

import Mathlib
import Definitions.hex_92.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsAdelicLattices
import Definitions.hex_30.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_IsIntegralVecCoordsOfMemAdelicLatticeOne
import Definitions.hex_16.hex_15.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_RelIndexNeZeroAndLeOfNsmulMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume
open Module Matrix TensorProduct NumberField IsDedekindDomain GroundTheory.Automorphic
open scoped Pointwise
variable {F E : Type*} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E]
variable {W : Type*} [AddCommGroup W] [Module E W] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Basis κ F E) (h : HermitianForm F E W)
  (v : Basis ι E W)
variable {b h v}
variable [IsTotallyReal F] [IsTotallyComplex E]

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_dictLattice_diagonal_mul_84cd6f76fb39 (d : ℤ) (γ : h.unitaryGroup)
    (g : unitaryPoints F E (gram h.toSesq v) (FinAdele F)) :
    dictLattice b h v d ((adeleSplit h v (hermitianDiagonal h v γ)).2 * g) = γ • dictLattice b h v d g := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«dictLattice_diagonal_mul» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_dictLattice_diagonal_mul_84cd6f76fb39
