-- Prove2me | Theorems.hex_98.hex_c6.Thm_P2M_GroundTheory_Automorphic_GJGlobal_Twist_infPartPi_eq__88153909c971
-- name    : P2M_GroundTheory_Automorphic_GJGlobal_Twist_infPartPi_eq__88153909c971
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:02:25.434118+00:00
-- url     : https://prove2.me/theorems/98c6ef3f-1645-5bbd-ab6e-dca8090a7894
-- title:
--   P2 M Ground Theory Automorphic GJGlobal Twist inf Part Pi eq  88153909c971: P2 M Ground Theory Automorphic GJGlobal Twist inf Part Pi eq  88153909c971
-- statement:
--   The P2 M Ground Theory Automorphic GJGlobal Twist inf Part Pi eq  88153909c971 construction uses the P2 M Ground Theory Automorphic GJGlobal Twist inf Part Pi eq  88153909c971 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalPoisson.lean#L163-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalPoisson.lean#L163-L163

import Mathlib
import Definitions.hex_a1.hex_81.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalModulus
import Definitions.hex_d3.hex_53.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixSchwartz
import Definitions.hex_6f.hex_e9.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalPoisson
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJGlobal
open NumberField NumberField.mixedEmbedding IsDedekindDomain MeasureTheory Measure Matrix
  GroundTheory.Global GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.GJMatrix
  GroundTheory.Automorphic.GJGlobal.Modulus
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 1000
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open GroundTheory.Automorphic.GJGlobal.Twist

theorem P2M_GroundTheory_Automorphic_GJGlobal_Twist_infPartPi_eq__88153909c971 (z : Fin n × Fin n → 𝔸[K]) : infPartPi z = fun p => infHom (z p) := by sorry

alias «GroundTheory».«Automorphic».«GJGlobal».«Twist».«infPartPi_eq'» := P2M_GroundTheory_Automorphic_GJGlobal_Twist_infPartPi_eq__88153909c971
