-- Prove2me | Theorems.hex_b1.hex_ac.Thm_GroundTheory_Automorphic_GJGlobal_UnfoldGL_conj_unipOne
-- name    : GroundTheory.Automorphic.GJGlobal.UnfoldGL.conj_unipOne
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:44:42.120745+00:00
-- url     : https://prove2.me/theorems/b1ac478b-82b5-5794-a672-d40a4956bcd3
-- title:
--   Unfold GL: conj unip One
-- statement:
--   The Unfold GL construction uses the conj unip One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalUnfoldSetup.lean#L195-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalUnfoldSetup.lean#L195-L199

import Mathlib
import Definitions.hex_f7.hex_a7.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalDefs
import Definitions.hex_fa.hex_53.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalUnfoldCount
import Definitions.hex_b6.hex_62.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalUnfoldRank
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_9e.hex_70.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsLintegralConstantTermL2SqLe
import Definitions.hex_ef.hex_c2.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalUnfoldSetup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Function NumberField
open scoped ENNReal NNReal NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJGlobal
noncomputable section
open GroundTheory.Automorphic.GJGlobal.UnfoldGL
open Reduction AutomorphicForm RightCosetSpace RankDecomp CuspidalSpectrum
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.GJGlobal.UnfoldGL.conj_unipOne {k : ℕ} {q : normOneGL K n} (hq : q ∈ parabolicOne K n k) (Z : UPos n k → 𝔸[K]) :
    q⁻¹ * unipOne K n k Z * q = unipOne K n k (conjUnip k q Z) := by sorry
