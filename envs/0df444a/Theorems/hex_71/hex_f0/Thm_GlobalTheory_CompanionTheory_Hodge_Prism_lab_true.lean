-- Prove2me | Theorems.hex_71.hex_f0.Thm_GlobalTheory_CompanionTheory_Hodge_Prism_lab_true
-- name    : GlobalTheory.CompanionTheory.Hodge.Prism.lab_true
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:15:30.689648+00:00
-- url     : https://prove2.me/theorems/71f048e4-cff7-5d40-a0a7-b387bf49c643
-- title:
--   Prism: lab true
-- statement:
--   The Prism construction uses the lab true property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HtpyStOfCxSt.lean#L278-L280
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HtpyStOfCxSt.lean#L278-L280

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_01.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HtpyStOfCxSt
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
open Simplicial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hodge GlobalTheory.CompanionTheory.Hodge.Prism
variable {R : Type} [CommRing R] {C D : Type} [Category.{0} C] [Category.{0} D]
  {F : C ⥤ CommAlgCat.{0} R} {G : D ⥤ CommAlgCat.{0} R} (m m' : CoefMap (RingHom.id R) F G) (θ : m.G ⟶ m'.G)
variable (hθ : ∀ T b, m'.α T (mp F (θ.app T) b) = m.α T b)

theorem GlobalTheory.CompanionTheory.Hodge.Prism.lab_true (k : ℕ) : lab (k + 1) 0 = OrderHom.const _ true := by sorry
