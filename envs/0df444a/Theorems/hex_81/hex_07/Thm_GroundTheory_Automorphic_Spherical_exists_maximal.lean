-- Prove2me | Theorems.hex_81.hex_07.Thm_GroundTheory_Automorphic_Spherical_exists_maximal
-- name    : GroundTheory.Automorphic.Spherical.exists_maximal
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:26:12.370227+00:00
-- url     : https://prove2.me/theorems/8107f2f1-89ec-510b-95ea-b57a1668fdef
-- title:
--   Spherical: exists maximal
-- statement:
--   The Spherical construction uses the exists maximal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SatakeTriangular.lean#L158-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SatakeTriangular.lean#L158-L176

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

theorem GroundTheory.Automorphic.Spherical.exists_maximal {h : SphericalHecke μ (F := F) (n := n)} {g₀ : GL (Fin n) F}
    (h₀ : (h : HeckeAlgebra μ) g₀ ≠ 0) :
    ∃ g₁, (h : HeckeAlgebra μ) g₁ ≠ 0 ∧ DomLE (cartanType F n g₀) (cartanType F n g₁) ∧
      ∀ g, (h : HeckeAlgebra μ) g ≠ 0 → DomLE (cartanType F n g₁) (cartanType F n g) →
        cartanType F n g = cartanType F n g₁ := by sorry
