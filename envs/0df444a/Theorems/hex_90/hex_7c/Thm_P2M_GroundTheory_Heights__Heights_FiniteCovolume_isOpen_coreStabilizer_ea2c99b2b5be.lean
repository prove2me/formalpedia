-- Prove2me | Theorems.hex_90.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_isOpen_coreStabilizer_ea2c99b2b5be
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_isOpen_coreStabilizer_ea2c99b2b5be
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:15:52.523372+00:00
-- url     : https://prove2.me/theorems/907c1eb4-8a6b-5175-b805-020a6da203a9
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume is Open core Stabilizer ea2c99b2b5be: P2 M Ground Theory Heights  Heights Finite Covolume is Open core Stabilizer ea2c99b2b5be
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume is Open core Stabilizer ea2c99b2b5be construction uses the P2 M Ground Theory Heights  Heights Finite Covolume is Open core Stabilizer ea2c99b2b5be property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/CoreLatticeEqOfMemCoreStabilizer.lean#L160-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/CoreLatticeEqOfMemCoreStabilizer.lean#L160-L191

import Mathlib
import Definitions.hex_bc.hex_da.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_AdelicLattice
import Definitions.hex_80.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_CoreLatticeEqOfMemCoreStabilizer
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
open Module Matrix TensorProduct Topology NumberField IsDedekindDomain GroundTheory.Automorphic
  GroundTheory.Global
attribute [local instance] tensorTopology finite_of_isQuadraticExtension isModuleTopology_tensor
  isTopologicalRing_tensor
variable {K : Type*} [Field K] [NumberField K]
variable {E : Type*} [Field E] [NumberField E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] (b : Basis κ K E)
variable (H : Matrix ι ι E)
variable {H}
variable (H)

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_isOpen_coreStabilizer_ea2c99b2b5be :
    IsOpen (coreStabilizer b H : Set (unitaryPoints K E H (FinAdele K))) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«isOpen_coreStabilizer» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_isOpen_coreStabilizer_ea2c99b2b5be
