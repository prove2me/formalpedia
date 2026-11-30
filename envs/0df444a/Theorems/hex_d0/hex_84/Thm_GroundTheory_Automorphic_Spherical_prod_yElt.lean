-- Prove2me | Theorems.hex_d0.hex_84.Thm_GroundTheory_Automorphic_Spherical_prod_yElt
-- name    : GroundTheory.Automorphic.Spherical.prod_yElt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T15:09:24.331158+00:00
-- url     : https://prove2.me/theorems/d0847c8b-cf02-512a-9579-29f461775334
-- title:
--   Spherical: prod y Elt
-- statement:
--   The Spherical construction uses the prod y Elt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SphericalIntegral.lean#L260-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SphericalIntegral.lean#L260-L265

import Mathlib
import Definitions.hex_12.hex_e1.Def_GroundTheory_AutomorphicForms_SphericalMinuscule
import Definitions.hex_48.hex_d0.Def_GroundTheory_AutomorphicForms_SphericalIntegral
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
open MeasureTheory Matrix GLnLocal Iwasawa HeckeAlgebra AddMonoidAlgebra Polynomial
open ValuativeRel (valuation)
open scoped ValuativeRel Pointwise
open GroundTheory.Automorphic.Spherical
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
local notation "π" => (GLnLocal.uniformizer F : F)
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]

theorem GroundTheory.Automorphic.Spherical.prod_yElt (S : Finset (Fin n)) :
    ∏ i ∈ S, yElt F i = ((qF F : ℂ) ^ S.card.choose 2 * (qF F : ℂ) ^ Fintype.card (Pairs S)) •
      monomial (lamS S) := by sorry
