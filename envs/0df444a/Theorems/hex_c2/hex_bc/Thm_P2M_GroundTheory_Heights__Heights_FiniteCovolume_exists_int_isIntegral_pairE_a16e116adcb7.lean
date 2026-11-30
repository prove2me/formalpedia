-- Prove2me | Theorems.hex_c2.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_exists_int_isIntegral_pairE_a16e116adcb7
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_exists_int_isIntegral_pairE_a16e116adcb7
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:21:53.060549+00:00
-- url     : https://prove2.me/theorems/c2bc0fc4-f571-5fb2-8c63-4b38b20c8c8e
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume exists int is Integral pair E a16e116adcb7: P2 M Ground Theory Heights  Heights Finite Covolume exists int is Integral pair E a16e116adcb7
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume exists int is Integral pair E a16e116adcb7 construction uses the P2 M Ground Theory Heights  Heights Finite Covolume exists int is Integral pair E a16e116adcb7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/IsIntegralVecCoordsOfMemAdelicLatticeOne.lean#L120-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/IsIntegralVecCoordsOfMemAdelicLatticeOne.lean#L120-L139

import Mathlib
import Definitions.hex_80.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_CoreLatticeEqOfMemCoreStabilizer
import Definitions.hex_64.hex_fc.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_Finiteness
import Definitions.hex_30.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_IsIntegralVecCoordsOfMemAdelicLatticeOne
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
variable {K : Type*} [Field K] [NumberField K]
variable {E : Type*} [Field E] [NumberField E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Basis κ K E)
variable (H : Matrix ι ι E)

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_exists_int_isIntegral_pairE_a16e116adcb7 : ∃ d : ℤ, d ≠ 0 ∧
    ∀ (g : unitaryPoints K E H (FinAdele K)) (x y : ι → K ⊗[K] E), x ∈ coreLattice b H g →
      y ∈ coreLattice b H g → IsIntegral ℤ ((d : E) * pairE H x y) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«exists_int_isIntegral_pairE» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_exists_int_isIntegral_pairE_a16e116adcb7
