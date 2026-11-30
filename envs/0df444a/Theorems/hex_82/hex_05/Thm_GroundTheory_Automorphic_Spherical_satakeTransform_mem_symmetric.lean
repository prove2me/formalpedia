-- Prove2me | Theorems.hex_82.hex_05.Thm_GroundTheory_Automorphic_Spherical_satakeTransform_mem_symmetric
-- name    : GroundTheory.Automorphic.Spherical.satakeTransform_mem_symmetric
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:26:12.622883+00:00
-- url     : https://prove2.me/theorems/82059f6b-5108-5a95-8751-8037d27417db
-- title:
--   Spherical: satake Transform mem symmetric
-- statement:
--   The Spherical construction uses the satake Transform mem symmetric property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SatakeTriangular.lean#L225-L302
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SatakeTriangular.lean#L225-L302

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

theorem GroundTheory.Automorphic.Spherical.satakeTransform_mem_symmetric (h : SphericalHecke μ (F := F) (n := n)) :
    satakeTransform μ h ∈ symmetricLaurent n := by sorry
