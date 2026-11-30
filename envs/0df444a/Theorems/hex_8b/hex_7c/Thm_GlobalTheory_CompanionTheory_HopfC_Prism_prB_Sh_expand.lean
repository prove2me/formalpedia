-- Prove2me | Theorems.hex_8b.hex_7c.Thm_GlobalTheory_CompanionTheory_HopfC_Prism_prB_Sh_expand
-- name    : GlobalTheory.CompanionTheory.HopfC.Prism.prB_Sh_expand
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:00:37.124473+00:00
-- url     : https://prove2.me/theorems/8b7c5ef2-34ac-58dc-957e-3a62792d69e1
-- title:
--   Prism: pr B Sh expand
-- statement:
--   The Prism construction uses the pr B Sh expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ShuffleCoboundaryFormula.lean#L170-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ShuffleCoboundaryFormula.lean#L170-L179

import Mathlib
import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
import Definitions.hex_7a.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShuffleCoboundaryFormula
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
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge GlobalTheory.CompanionTheory.HopfC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HopfC GlobalTheory.CompanionTheory.HopfC.Prism
variable {R : Type} [CommRing R] {C : Type} [Category.{0} C] (F : C ⥤ CommAlgCat.{0} R)
variable {F}

theorem GlobalTheory.CompanionTheory.HopfC.Prism.prB_Sh_expand {n : ℕ} (w : Cn (box F) (n + 1)) :
    ∑ j : Fin (n + 1 + 1), ((-1 : R) ^ (j : ℕ)) • prB F (dl j) (Sh F n w) =
      ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1 + 1), ((-1 : R) ^ (k + j)) • bT F w k j := by sorry
