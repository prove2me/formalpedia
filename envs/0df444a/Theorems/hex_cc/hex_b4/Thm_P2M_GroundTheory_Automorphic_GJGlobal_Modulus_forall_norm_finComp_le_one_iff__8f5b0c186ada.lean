-- Prove2me | Theorems.hex_cc.hex_b4.Thm_P2M_GroundTheory_Automorphic_GJGlobal_Modulus_forall_norm_finComp_le_one_iff__8f5b0c186ada
-- name    : P2M_GroundTheory_Automorphic_GJGlobal_Modulus_forall_norm_finComp_le_one_iff__8f5b0c186ada
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:15:26.796129+00:00
-- url     : https://prove2.me/theorems/ccb43433-ede7-5b44-8d1c-9ff2580fe9be
-- title:
--   P2 M Ground Theory Automorphic GJGlobal Modulus forall norm fin Comp le one iff  8f5b0c186ada: P2 M Ground Theory Automorphic GJGlobal Modulus forall norm fin Comp le one iff  8f5b0c186ada
-- statement:
--   The P2 M Ground Theory Automorphic GJGlobal Modulus forall norm fin Comp le one iff  8f5b0c186ada construction uses the P2 M Ground Theory Automorphic GJGlobal Modulus forall norm fin Comp le one iff  8f5b0c186ada property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/UnitriangularMeasure/AdeleCoordinateMeasure/GJGlobalModulus.lean#L101-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/UnitriangularMeasure/AdeleCoordinateMeasure/GJGlobalModulus.lean#L101-L112

import Mathlib
import Definitions.hex_8d.hex_9e.Def_GroundTheory_AutomorphicForms_GL2_IdeleModuleDetOfMemMaxCompact
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
import Definitions.hex_cd.hex_c1.Def_GroundTheory_AutomorphicForms_ReductionIwasawa
import Definitions.hex_81.hex_a8.Def_GroundTheory_AutomorphicForms_ReductionHeight
import Definitions.hex_96.hex_71.Def_CompanionTheory_AutomorphicTheory_UnitriangularMeasure_AdeleCoordinateMeasure_GJGlobalModulus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJGlobal GroundTheory.Automorphic.GJGlobal.Modulus
open NumberField IsDedekindDomain MeasureTheory Measure Matrix GroundTheory.Global
  GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.GJMatrix
open scoped NumberField.AdeleRing ENNReal NNReal
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem P2M_GroundTheory_Automorphic_GJGlobal_Modulus_forall_norm_finComp_le_one_iff__8f5b0c186ada (x : Fin n → 𝔸[K]) :
    (∀ v : HeightOneSpectrum (𝓞 K), ‖finComp v x‖ ≤ 1) ↔
      ∀ i, (x i).2 ∈ integralFiniteAdeles (𝓞 K) K := by sorry

alias «GroundTheory».«Automorphic».«GJGlobal».«Modulus».«forall_norm_finComp_le_one_iff'» := P2M_GroundTheory_Automorphic_GJGlobal_Modulus_forall_norm_finComp_le_one_iff__8f5b0c186ada
