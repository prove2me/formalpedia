-- Prove2me | Theorems.hex_c1.hex_5c.Thm_GlobalTheory_GeoActCompare_exists_glEquiv_of_surjective
-- name    : GlobalTheory.GeoActCompare.exists_glEquiv_of_surjective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:48:49.012327+00:00
-- url     : https://prove2.me/theorems/c15ca947-c011-5a99-b7cb-5ffba0802a0b
-- title:
--   Geo Act Compare: exists gl Equiv of surjective
-- statement:
--   The Geo Act Compare construction uses the exists gl Equiv of surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelGroupMatrixIsomorphism.lean#L11-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelGroupMatrixIsomorphism.lean#L11-L45

import Mathlib
import Definitions.hex_28.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorResIEqResS
import Definitions.hex_9f.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelGroupMatrixIsomorphism
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Lev GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.GeoActCompare
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option autoImplicit false
open GlobalTheory GlobalTheory.GeoActCompare

theorem GlobalTheory.GeoActCompare.exists_glEquiv_of_surjective {A R M : Type} [CommRing A] [CommRing R] [Algebra A R] [AddCommGroup M]
    [Module A M] [Module R M] [IsScalarTower A R M] (hs : Function.Surjective (algebraMap A R)) {r : ℕ}
    (φ : M ≃ₗ[A] (Fin r → R)) :
    ∃ θ : GL (Fin r) R ≃* (M ≃ₗ[A] M), (∀ g q, φ (θ g q) = g.1.mulVec (φ q)) ∧
      ∀ g, LinearEquiv.det ((θ g).extendScalarsOfSurjective hs) = Matrix.GeneralLinearGroup.det g := by sorry
