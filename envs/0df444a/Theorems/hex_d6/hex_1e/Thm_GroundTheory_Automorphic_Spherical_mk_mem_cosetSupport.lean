-- Prove2me | Theorems.hex_d6.hex_1e.Thm_GroundTheory_Automorphic_Spherical_mk_mem_cosetSupport
-- name    : GroundTheory.Automorphic.Spherical.mk_mem_cosetSupport
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:26:18.843851+00:00
-- url     : https://prove2.me/theorems/d61e0722-43d7-548d-9c1b-4452bcdd77da
-- title:
--   Spherical: mk mem coset Support
-- statement:
--   The Spherical construction uses the mk mem coset Support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SatakeTriangular.lean#L118-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SatakeTriangular.lean#L118-L122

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

theorem GroundTheory.Automorphic.Spherical.mk_mem_cosetSupport {h : SphericalHecke μ (F := F) (n := n)} {g : GL (Fin n) F}
    (hg : (h : HeckeAlgebra μ) g ≠ 0) :
    (QuotientGroup.mk g : GL (Fin n) F ⧸ integralGL F n) ∈ cosetSupport h := by sorry
