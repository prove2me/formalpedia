-- Prove2me | Theorems.hex_5e.hex_62.Thm_P2M_GlobalTheory_CompanionTheory_HopfC_ConPr_tmap_id_eq__cd724bc6c99f
-- name    : P2M_GlobalTheory_CompanionTheory_HopfC_ConPr_tmap_id_eq__cd724bc6c99f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:09:06.352135+00:00
-- url     : https://prove2.me/theorems/5e62898d-dc70-4dbb-a3b4-94e19d626a34
-- title:
--   P2 M Global Theory Companion Theory Hopf C Con Pr tmap id eq  cd724bc6c99f: P2 M Global Theory Companion Theory Hopf C Con Pr tmap id eq  cd724bc6c99f
-- statement:
--   The P2 M Global Theory Companion Theory Hopf C Con Pr tmap id eq  cd724bc6c99f construction uses the P2 M Global Theory Companion Theory Hopf C Con Pr tmap id eq  cd724bc6c99f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContractionNaturalInFaceMaps.lean#L72-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContractionNaturalInFaceMaps.lean#L72-L78

import Mathlib
import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
import Definitions.hex_d2.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractionNaturalInFaceMaps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge GlobalTheory.CompanionTheory.HopfC
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HopfC GlobalTheory.CompanionTheory.HopfC.ConPr

theorem P2M_GlobalTheory_CompanionTheory_HopfC_ConPr_tmap_id_eq__cd724bc6c99f {R : Type} [CommRing R] {A A' B : Type} [CommRing A] [CommRing A'] [CommRing B]
    [Algebra R A] [Algebra R A'] [Algebra R B] (g : A →ₐ[R] A') (t : A ⊗[R] B) :
    Algebra.TensorProduct.map g (AlgHom.id R B) t = LinearMap.rTensor B g.toLinearMap t := by sorry

alias «GlobalTheory».«CompanionTheory».«HopfC».«ConPr».«tmap_id_eq'» := P2M_GlobalTheory_CompanionTheory_HopfC_ConPr_tmap_id_eq__cd724bc6c99f
