-- Prove2me | Theorems.hex_54.hex_dc.Thm_GroundTheory_Automorphic_Spherical_apply_sum
-- name    : GroundTheory.Automorphic.Spherical.apply_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:26:23.615267+00:00
-- url     : https://prove2.me/theorems/54dcaa51-9aa6-5f3e-862f-40da028f7e1d
-- title:
--   Spherical: apply sum
-- statement:
--   The Spherical construction uses the apply sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SatakeTriangular.lean#L216-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SatakeTriangular.lean#L216-L223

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

theorem GroundTheory.Automorphic.Spherical.apply_sum {ι : Type*} (s : Finset ι) (f : ι → SphericalHecke μ (F := F) (n := n))
    (g : GL (Fin n) F) :
    ((∑ i ∈ s, f i : SphericalHecke μ (F := F) (n := n)) : HeckeAlgebra μ) g =
      ∑ i ∈ s, (f i : HeckeAlgebra μ) g := by sorry
