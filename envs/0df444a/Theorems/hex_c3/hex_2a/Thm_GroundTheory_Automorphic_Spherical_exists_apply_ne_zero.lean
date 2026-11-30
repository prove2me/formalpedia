-- Prove2me | Theorems.hex_c3.hex_2a.Thm_GroundTheory_Automorphic_Spherical_exists_apply_ne_zero
-- name    : GroundTheory.Automorphic.Spherical.exists_apply_ne_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:26:23.490221+00:00
-- url     : https://prove2.me/theorems/c32afced-4611-5d53-90ce-d1fce690b47d
-- title:
--   Spherical: exists apply ne zero
-- statement:
--   The Spherical construction uses the exists apply ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SatakeTriangular.lean#L178-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SatakeTriangular.lean#L178-L183

import Mathlib
import Definitions.hex_a8.hex_28.Def_GroundTheory_AutomorphicForms_SatakeNormalized
import Definitions.hex_ea.hex_ec.Def_GroundTheory_AutomorphicForms_SatakeTriangular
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
open MeasureTheory GLnLocal Iwasawa HeckeAlgebra AddMonoidAlgebra
open GroundTheory.Automorphic.Spherical
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]

theorem GroundTheory.Automorphic.Spherical.exists_apply_ne_zero {h : SphericalHecke μ (F := F) (n := n)} (hne : h ≠ 0) :
    ∃ g, (h : HeckeAlgebra μ) g ≠ 0 := by sorry
