-- Prove2me | Theorems.hex_a1.hex_d8.Thm_GlobalTheory_CompanionTheory_HopfC_ConPr_con_pr
-- name    : GlobalTheory.CompanionTheory.HopfC.ConPr.con_pr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:00:33.93661+00:00
-- url     : https://prove2.me/theorems/a1d82227-f2ce-5275-b5eb-c6f7393b885c
-- title:
--   Con Pr: con pr
-- statement:
--   The Con Pr construction uses the con pr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContractionNaturalInFaceMaps.lean#L89-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContractionNaturalInFaceMaps.lean#L89-L90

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

theorem GlobalTheory.CompanionTheory.HopfC.ConPr.con_pr : ∀ {R : Type} [CommRing R] {C : Type} [Category.{0} C] (F : C ⥤ CommAlgCat.{0} R) {p p' q q' : ℕ} [Finite (Fin (p + 1) ⥤ C)] [Finite (Fin (p' + 1) ⥤ C)] (Ξ : Cn F p →ₗ[R] R) (Ξ' : Cn F p' →ₗ[R] R) (e : Fin (q + 1) →o Fin (q' + 1)) (e' : Fin (p + 1) →o Fin (p' + 1)), (∀ B : Bi F p q, Con F Ξ q' (prB F e B) = pr F e (Con F Ξ q B)) ∧ (∀ B : Bi F p q, Con F Ξ' q (prA F e' B) = Con F (Ξ' ∘ₗ (pr F e').toLinearMap) q B) := by sorry
