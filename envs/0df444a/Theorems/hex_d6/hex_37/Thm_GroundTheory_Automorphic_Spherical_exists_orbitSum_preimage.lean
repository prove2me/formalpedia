-- Prove2me | Theorems.hex_d6.hex_37.Thm_GroundTheory_Automorphic_Spherical_exists_orbitSum_preimage
-- name    : GroundTheory.Automorphic.Spherical.exists_orbitSum_preimage
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:26:23.489199+00:00
-- url     : https://prove2.me/theorems/d637a3c1-86e3-5b8f-9c20-d2b288754993
-- title:
--   Spherical: exists orbit Sum preimage
-- statement:
--   The Spherical construction uses the exists orbit Sum preimage property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SatakeTriangular.lean#L185-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SatakeTriangular.lean#L185-L214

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

theorem GroundTheory.Automorphic.Spherical.exists_orbitSum_preimage {ν : Fin n → ℤ} (hν : Cartan.IsDominant ν) :
    ∃ h : SphericalHecke μ (F := F) (n := n), satakeTransform μ h = orbitSum ν ∧
      (∀ g, (h : HeckeAlgebra μ) g ≠ 0 → DomLE (cartanType F n g) ν) ∧
      (h : HeckeAlgebra μ) (Cartan.diagPow F n ν) ≠ 0 := by sorry
