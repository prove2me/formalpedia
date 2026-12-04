-- Prove2me | Theorems.hex_8f.hex_26.Thm_GroundTheory_Automorphic_Spherical_eq_of_bdd_digitSum_sub
-- name    : GroundTheory.Automorphic.Spherical.eq_of_bdd_digitSum_sub
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T16:21:05.194151+00:00
-- url     : https://prove2.me/theorems/8f26f7ab-9b69-59e4-964d-8684eb04382b
-- title:
--   Spherical: eq of bdd digit Sum sub
-- statement:
--   The Spherical construction uses the eq of bdd digit Sum sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJUnramifiedCosets.lean#L70-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJUnramifiedCosets.lean#L70-L111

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

theorem GroundTheory.Automorphic.Spherical.eq_of_bdd_digitSum_sub (m : ℕ) {a b : Fin m → 𝓀[F]}
    (h : Bdd F m (digitSum F m a - digitSum F m b)) : a = b := by sorry
