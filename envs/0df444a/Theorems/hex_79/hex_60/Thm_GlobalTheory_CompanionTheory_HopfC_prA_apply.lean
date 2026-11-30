-- Prove2me | Theorems.hex_79.hex_60.Thm_GlobalTheory_CompanionTheory_HopfC_prA_apply
-- name    : GlobalTheory.CompanionTheory.HopfC.prA_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:24:23.50812+00:00
-- url     : https://prove2.me/theorems/79603c7c-3ee5-416b-89a9-57e09b2c062f
-- title:
--   Hopf C: pr A apply
-- statement:
--   The Hopf C construction uses the pr A apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Cup1CoboundaryMemBoundaries.lean#L317-L320
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Cup1CoboundaryMemBoundaries.lean#L317-L320

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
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
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HopfC
variable {R : Type} [CommRing R] {C : Type} [Category.{0} C] (F : C ⥤ CommAlgCat.{0} R)
variable {F}
variable (F)
variable {F}
variable (F)
variable {F}

theorem GlobalTheory.CompanionTheory.HopfC.prA_apply {p p' q : ℕ} (e : Fin (p + 1) →o Fin (p' + 1)) (B : Bi F p q) (a : Fin (p' + 1) ⥤ C)
    (b : Fin (q + 1) ⥤ C) :
    prA F e B a b = Algebra.TensorProduct.map (mp F (a.map (homOfLE (Fin.le_last (e (Fin.last p)))))) (AlgHom.id R _)
      (B (e.monotone.functor ⋙ a) b) := by sorry
