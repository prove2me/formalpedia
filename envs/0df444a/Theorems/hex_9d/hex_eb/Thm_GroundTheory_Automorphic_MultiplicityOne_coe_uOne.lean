-- Prove2me | Theorems.hex_9d.hex_eb.Thm_GroundTheory_Automorphic_MultiplicityOne_coe_uOne
-- name    : GroundTheory.Automorphic.MultiplicityOne.coe_uOne
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T14:58:22.160167+00:00
-- url     : https://prove2.me/theorems/9deb90ac-a55a-5842-a5e3-33fe00a54fa6
-- title:
--   Multiplicity One: coe u One
-- statement:
--   The Multiplicity One construction uses the coe u One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/NormOne.lean#L121-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/NormOne.lean#L121-L122

import Mathlib
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_a2.hex_d4.Def_GroundTheory_AutomorphicForms_MultiplicityOne_NormOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.MultiplicityOne
set_option linter.unusedSectionVars false
open Reduction AutomorphicForm RightCosetSpace CuspidalSpectrum FourierWhittaker
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => rationalGLOne K n

theorem GroundTheory.Automorphic.MultiplicityOne.coe_uOne (X : Pos n → 𝔸[K]) :
    (uOne X : AdelicGLn.AdelicGL K n) = uGL X := by sorry

attribute [defeq] GroundTheory.Automorphic.MultiplicityOne.coe_uOne
