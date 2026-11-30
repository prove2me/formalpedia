-- Prove2me | Theorems.hex_a9.hex_57.Thm_GlobalTheory_CompanionTheory_Hodge_Prism_cof_P
-- name    : GlobalTheory.CompanionTheory.Hodge.Prism.cof_P
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:06:56.167424+00:00
-- url     : https://prove2.me/theorems/a9578e40-45dd-4142-89ee-c651bfe74988
-- title:
--   Prism: cof P
-- statement:
--   The Prism construction uses the cof P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HtpyStOfCxSt.lean#L81-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HtpyStOfCxSt.lean#L81-L85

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
variable {R : Type} [CommRing R] {D : Type} [Category.{0} D] (G : D ⥤ CommAlgCat.{0} R)

theorem GlobalTheory.CompanionTheory.Hodge.Prism.cof_P {k n : ℕ} (a : ⦋k⦌ ⟶ ⦋n⦌) (l : Fin (k + 1) →o Bool) (i : Fin (n + 2)) (f : Cn (Cyl G) k) :
    cof G n i (P G a l f) = P G (a ≫ SimplexCategory.δ i) l f := by sorry
