-- Prove2me | Theorems.hex_9a.hex_42.Thm_GroundTheory_Automorphic_GJGlobal_coe_ratEquiv
-- name    : GroundTheory.Automorphic.GJGlobal.coe_ratEquiv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:29:51.580928+00:00
-- url     : https://prove2.me/theorems/9a421820-3de6-5fc5-b184-cee0eb12374f
-- title:
--   GJGlobal: coe rat Equiv
-- statement:
--   The GJGlobal construction uses the coe rat Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalMellin.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalMellin.lean#L37-L39

import Mathlib
import Definitions.hex_6f.hex_23.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalHaar
import Definitions.hex_e3.hex_82.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalMellin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Set ComplexConjugate
open scoped NumberField.AdeleRing ENNReal NNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open Reduction RightCosetSpace GroundTheory.Global
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.GJGlobal.coe_ratEquiv (γ : GL (Fin n) K) :
    ((ratEquiv γ : rationalGLOne K n) : normOneGL K n) = ratElt γ := by sorry

attribute [defeq] GroundTheory.Automorphic.GJGlobal.coe_ratEquiv
