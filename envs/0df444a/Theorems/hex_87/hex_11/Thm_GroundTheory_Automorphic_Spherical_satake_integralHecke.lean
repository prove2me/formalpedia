-- Prove2me | Theorems.hex_87.hex_11.Thm_GroundTheory_Automorphic_Spherical_satake_integralHecke
-- name    : GroundTheory.Automorphic.Spherical.satake_integralHecke
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:59:16.364368+00:00
-- url     : https://prove2.me/theorems/871120f9-f506-5e6d-8a62-73a35ebcc1e3
-- title:
--   Spherical: satake integral Hecke
-- statement:
--   The Spherical construction uses the satake integral Hecke property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJUnramifiedCosets.lean#L514-L554
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJUnramifiedCosets.lean#L514-L554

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
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]

theorem GroundTheory.Automorphic.Spherical.satake_integralHecke (k : ℕ) :
    satake μ (integralHecke μ k) = (μ.real (integralGL F n : Set (GL (Fin n) F)) : ℂ) •
      ∑ l ∈ Finset.Nat.antidiagonalTuple n k,
        ((Nat.card (NormalData F l) : ℂ) • monomial (fun i => (l i : ℤ))) := by sorry
