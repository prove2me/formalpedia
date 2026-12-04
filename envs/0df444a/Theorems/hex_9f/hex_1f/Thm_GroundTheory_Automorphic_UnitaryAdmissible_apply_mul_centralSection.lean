-- Prove2me | Theorems.hex_9f.hex_1f.Thm_GroundTheory_Automorphic_UnitaryAdmissible_apply_mul_centralSection
-- name    : GroundTheory.Automorphic.UnitaryAdmissible.apply_mul_centralSection
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:30:56.454749+00:00
-- url     : https://prove2.me/theorems/9f1f7f08-be61-5ae3-8973-3c0fee95c805
-- title:
--   Unitary Admissible: apply mul central Section
-- statement:
--   The Unitary Admissible construction uses the apply mul central Section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/UnitaryAdmissible/CuspCentral.lean#L90-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/UnitaryAdmissible/CuspCentral.lean#L90-L153

import Mathlib
import Definitions.hex_70.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsAreCuspForms
import Definitions.hex_2e.hex_b6.Def_GroundTheory_AutomorphicForms_DixmierMalliavinBasic
import Definitions.hex_7b.hex_9a.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspCentral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.UnitaryAdmissible
open NumberField NumberField.InfinitePlace AutomorphicForm CuspidalSpectrum Reduction
open scoped NumberField.AdeleRing
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.UnitaryAdmissible.apply_mul_centralSection {φ : cuspForms K n} {c : ℂ}
    (hφ : lieActionCusp K n (centralZ K n) φ = c • φ) (g : AdelicGLn.AdelicGL K n)
    (s : {r : ℝ // 0 < r}) :
    (φ : AdelicGLn.AdelicGL K n → ℂ) (g * centralSection K n s) =
      Complex.exp (c * Real.log s) * (φ : AdelicGLn.AdelicGL K n → ℂ) g := by sorry
