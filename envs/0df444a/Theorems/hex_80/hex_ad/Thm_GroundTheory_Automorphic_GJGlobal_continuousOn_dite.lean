-- Prove2me | Theorems.hex_80.hex_ad.Thm_GroundTheory_Automorphic_GJGlobal_continuousOn_dite
-- name    : GroundTheory.Automorphic.GJGlobal.continuousOn_dite
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T20:41:23.488874+00:00
-- url     : https://prove2.me/theorems/80ad97ea-3118-5d2b-8100-92038e355927
-- title:
--   GJGlobal: continuous On dite
-- statement:
--   The GJGlobal construction uses the continuous On dite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobal.lean#L18-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobal.lean#L18-L26

import Mathlib
import Definitions.hex_be.hex_d8.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalBound
import Definitions.hex_e1.hex_59.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalEntire
import Definitions.hex_0a.hex_05.Def_GroundTheory_AutomorphicForms_GL2_GJGlobal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField ComplexConjugate Asymptotics
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open Reduction AutomorphicForm RightCosetSpace GJMatrix
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.GJGlobal.continuousOn_dite {f : {r : ℝ // 0 < r} → ℂ} (hf : Continuous f) :
    ContinuousOn (fun t : ℝ => if h : 0 < t then f ⟨t, h⟩ else 0) (Ioi 0) := by sorry
