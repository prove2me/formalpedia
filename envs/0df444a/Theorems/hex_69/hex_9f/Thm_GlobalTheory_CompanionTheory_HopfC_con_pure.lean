-- Prove2me | Theorems.hex_69.hex_9f.Thm_GlobalTheory_CompanionTheory_HopfC_con_pure
-- name    : GlobalTheory.CompanionTheory.HopfC.con_pure
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:52:54.563482+00:00
-- url     : https://prove2.me/theorems/699f93e7-87d1-47c5-a4cb-7a347eca0570
-- title:
--   Hopf C: con pure
-- statement:
--   The Hopf C construction uses the con pure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Cup1CoboundaryMemBoundaries.lean#L400-L409
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Cup1CoboundaryMemBoundaries.lean#L400-L409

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
variable (F)

theorem GlobalTheory.CompanionTheory.HopfC.con_pure {I : Type} [Finite I] (V : I → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)] (M : Type)
    [AddCommGroup M] [Module R M] (Ξ : (∀ i, V i) →ₗ[R] R) (f : ∀ i, V i) (m : M) :
    con V M Ξ (fun i ↦ f i ⊗ₜ m) = Ξ f • m := by sorry
