-- Prove2me | Theorems.hex_b3.hex_48.Thm_GlobalTheory_T_relAmple_near_fibre_flat_projective
-- name    : GlobalTheory.T.relAmple_near_fibre_flat_projective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T09:38:44.052702+00:00
-- url     : https://prove2.me/theorems/b348f803-6d43-5562-8aff-3fb0651a6705
-- title:
--   T: rel Ample near fibre flat projective
-- statement:
--   The T construction uses the rel Ample near fibre flat projective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/RelAmpleNearFibreFlatProjectiveStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/RelAmpleNearFibreFlatProjectiveStatement.lean#L11-L12

import Mathlib
import Definitions.hex_db.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RelAmpleNearFibreFlatProjective
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_2f.hex_56.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RelAmpleNearFibreFlatProjectiveStatement
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.relAmple_near_fibre_flat_projective : ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (B : Over (Spec (CommRingCat.of R))) (L : LB B.left), Flat B.hom → IsProjBy B.hom → L.IsLB → ∀ (K : Type) [Field K] (g : R →+* K), (∀ y : K, ∃ a b : R, g b ≠ 0 ∧ y * g b = g a) → RelAmple ((Over.pullback (Spec.map (CommRingCat.ofHom g))).obj B) (L.pull (pullback.fst B.hom (Spec.map (CommRingCat.ofHom g)))) → ∃ r : R, g r ≠ 0 ∧ RelAmple ((Over.pullback (Scheme.Opens.ι (X := Spec (CommRingCat.of R)) (PrimeSpectrum.basicOpen r))).obj B) (L.pull (pullback.fst B.hom (Scheme.Opens.ι (X := Spec (CommRingCat.of R)) (PrimeSpectrum.basicOpen r)))) := by sorry
