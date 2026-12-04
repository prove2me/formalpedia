-- Prove2me | Theorems.hex_84.hex_82.Thm_GroundTheory_Automorphic_Spherical_iwasawaExponent_normalGL
-- name    : GroundTheory.Automorphic.Spherical.iwasawaExponent_normalGL
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:59:15.662635+00:00
-- url     : https://prove2.me/theorems/84829181-b8b8-5adb-809a-640fd2bf5527
-- title:
--   Spherical: iwasawa Exponent normal GL
-- statement:
--   The Spherical construction uses the iwasawa Exponent normal GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJUnramifiedCosets.lean#L161-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJUnramifiedCosets.lean#L161-L174

import Mathlib
import Definitions.hex_74.hex_40.Def_GroundTheory_AutomorphicForms_Satake
import Definitions.hex_ec.hex_86.Def_GroundTheory_AutomorphicForms_GL2_GJUnramifiedDegree
import Definitions.hex_87.hex_42.Def_GroundTheory_AutomorphicForms_GL2_GJUnramifiedCosets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open MeasureTheory Matrix GLnLocal Iwasawa HeckeAlgebra AddMonoidAlgebra
open ValuativeRel (valuation)
open scoped ValuativeRel Pointwise
open GroundTheory.Automorphic.Spherical
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
local notation "ϖ" => (GLnLocal.uniformizer F : F)

theorem GroundTheory.Automorphic.Spherical.iwasawaExponent_normalGL (l : Fin n → ℕ) (c : NormalData F l) :
    iwasawaExponent F n (normalGL F l c) = fun i => (l i : ℤ) := by sorry
