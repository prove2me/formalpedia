-- Prove2me | Theorems.hex_66.hex_fb.Thm_GroundTheory_Automorphic_GJGlobal_ratMat_mul
-- name    : GroundTheory.Automorphic.GJGlobal.ratMat_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:08:50.657219+00:00
-- url     : https://prove2.me/theorems/66fb17d6-bf27-5430-b63b-5be38dc11a7e
-- title:
--   GJGlobal: rat Mat mul
-- statement:
--   The GJGlobal construction uses the rat Mat mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalDefs.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalDefs.lean#L21-L22

import Mathlib
import Definitions.hex_d3.hex_53.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixSchwartz
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_f7.hex_a7.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField ComplexConjugate
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open Reduction RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.GJGlobal.ratMat_mul (ξ η : Matrix (Fin n) (Fin n) K) : ratMat (ξ * η) = ratMat ξ * ratMat η := by sorry
