-- Prove2me | Theorems.hex_96.hex_f3.Thm_GlobalTheory_AbMonoIsoAny_exists_away_bijective_of_fg
-- name    : GlobalTheory.AbMonoIsoAny.exists_away_bijective_of_fg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T06:39:47.452268+00:00
-- url     : https://prove2.me/theorems/96f341b4-b107-57b4-b8eb-8bf8c0d3cc85
-- title:
--   Ab Mono Iso Any: exists away bijective of fg
-- statement:
--   The Ab Mono Iso Any construction uses the exists away bijective of fg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianSchemeIsIsoOfMonoSameDimension.lean#L14-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianSchemeIsIsoOfMonoSameDimension.lean#L14-L55

import Mathlib
import Definitions.hex_69.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoOfIsClosedImmersion
import Definitions.hex_37.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeIsIsoOfMonoSameDimension
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbMonoIsoAny
open GlobalTheory.NearFibreIso GlobalTheory.DenseFibreIso

theorem GlobalTheory.AbMonoIsoAny.exists_away_bijective_of_fg {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (R K : Type) [CommRing R] [CommRing K]
    [Algebra R K] [Algebra R A] [Algebra R B] [IsScalarTower R A B] [Module.Flat R B]
    (hs : Function.Surjective (algebraMap A B))
    (hfg : (RingHom.ker (algebraMap A B)).FG)
    (h : Function.Injective
      (Algebra.TensorProduct.includeLeftRingHom : (A ⊗[R] K) →+* (A ⊗[R] K) ⊗[A] B))
    (m : PrimeSpectrum (A ⊗[R] K)) :
    ∃ a : A, algebraMap A (A ⊗[R] K) a ∉ m.asIdeal ∧ Function.Bijective
      (Algebra.TensorProduct.includeLeftRingHom :
        Localization.Away a →+* Localization.Away a ⊗[A] B) := by sorry
