-- Prove2me | Theorems.hex_61.hex_ad.Thm_GlobalTheory_CompanionTheory_ConeCech_aL_closed
-- name    : GlobalTheory.CompanionTheory.ConeCech.aL_closed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:49:49.95367+00:00
-- url     : https://prove2.me/theorems/61adda29-b838-57f2-ab66-9dfbf70d2ef3
-- title:
--   Cone Cech: a L closed
-- statement:
--   The Cone Cech construction uses the a L closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CechDOneZero.lean#L56-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CechDOneZero.lean#L56-L62

import Mathlib
import Definitions.hex_44.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_CechDefs
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_05.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechDOneZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeCech
variable {R : Type} [CommRing R] {D : Type 1} [Category.{0} D] (A : D ⥤ CommAlgCat.{0} R)

theorem GlobalTheory.CompanionTheory.ConeCech.aL_closed {p : ℕ} (β : Fin (p + 1) → Co A 1) (hβ : ∀ i j, CH.d _ 1 (β i) = CH.d _ 1 (β j)) :
    CH.d _ p (aL A β) = 0 := by sorry
