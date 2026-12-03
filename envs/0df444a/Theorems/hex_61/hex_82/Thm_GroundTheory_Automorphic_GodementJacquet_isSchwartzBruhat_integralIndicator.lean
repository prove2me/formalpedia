-- Prove2me | Theorems.hex_61.hex_82.Thm_GroundTheory_Automorphic_GodementJacquet_isSchwartzBruhat_integralIndicator
-- name    : GroundTheory.Automorphic.GodementJacquet.isSchwartzBruhat_integralIndicator
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T09:02:23.537521+00:00
-- url     : https://prove2.me/theorems/61828690-02b7-5608-a116-082ee52807db
-- title:
--   Godement Jacquet: is Schwartz Bruhat integral Indicator
-- statement:
--   The Godement Jacquet construction uses the is Schwartz Bruhat integral Indicator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJUnramified.lean#L123-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJUnramified.lean#L123-L137

import Mathlib
import Definitions.hex_87.hex_42.Def_GroundTheory_AutomorphicForms_GL2_GJUnramifiedCosets
import Definitions.hex_c6.hex_61.Def_GroundTheory_AutomorphicForms_GL2_GJUnramified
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
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic Iwasawa MeasureTheory Polynomial Spherical HeckeAlgebra
open scoped ValuativeRel
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}

theorem GroundTheory.Automorphic.GodementJacquet.isSchwartzBruhat_integralIndicator : IsSchwartzBruhat (integralIndicator F n) := by sorry
