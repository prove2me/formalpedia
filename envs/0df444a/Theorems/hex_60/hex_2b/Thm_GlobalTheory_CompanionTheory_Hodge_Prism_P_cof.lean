-- Prove2me | Theorems.hex_60.hex_2b.Thm_GlobalTheory_CompanionTheory_Hodge_Prism_P_cof
-- name    : GlobalTheory.CompanionTheory.Hodge.Prism.P_cof
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:05:10.437838+00:00
-- url     : https://prove2.me/theorems/602bf936-b87b-4f6a-8721-a2d37572211f
-- title:
--   Prism: P cof
-- statement:
--   The Prism construction uses the P cof property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HtpyStOfCxSt.lean#L87-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HtpyStOfCxSt.lean#L87-L92

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_01.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HtpyStOfCxSt
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp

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

theorem GlobalTheory.CompanionTheory.Hodge.Prism.P_cof {k n : ℕ} (a : ⦋k + 1⦌ ⟶ ⦋n⦌) (l : Fin (k + 2) →o Bool) (i : Fin (k + 2)) (f : Cn (Cyl G) k) :
    P G a l (cof (Cyl G) k i f) =
      P G (SimplexCategory.δ i ≫ a) (l.comp (Fin.succAboveOrderEmb i).toOrderHom) f := by sorry
