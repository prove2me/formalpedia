-- Prove2me | Theorems.hex_ca.hex_e8.Thm_GlobalTheory_CompanionTheory_HopfC_bv_apply
-- name    : GlobalTheory.CompanionTheory.HopfC.bv_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T04:27:04.844087+00:00
-- url     : https://prove2.me/theorems/cae8461a-0925-43d7-80d2-a54cc0080a6b
-- title:
--   Hopf C: bv apply
-- statement:
--   The Hopf C construction uses the bv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Cup1CoboundaryMemBoundaries.lean#L312-L315
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Cup1CoboundaryMemBoundaries.lean#L312-L315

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

theorem GlobalTheory.CompanionTheory.HopfC.bv_apply {N p q : ℕ} (ρ₁ : Fin (N + 1) →o Fin (p + 1)) (ρ₂ : Fin (N + 1) →o Fin (q + 1)) (w : Cn (box F) N)
    (a : Fin (p + 1) ⥤ C) (b : Fin (q + 1) ⥤ C) :
    bv F ρ₁ ρ₂ w a b = Algebra.TensorProduct.map (mp F (a.map (homOfLE (Fin.le_last (ρ₁ (Fin.last N))))))
      (mp F (b.map (homOfLE (Fin.le_last (ρ₂ (Fin.last N)))))) (w (bichain ρ₁ ρ₂ a b)) := by sorry
