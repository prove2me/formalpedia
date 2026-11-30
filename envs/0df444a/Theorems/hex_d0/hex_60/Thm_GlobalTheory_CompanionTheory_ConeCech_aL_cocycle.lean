-- Prove2me | Theorems.hex_d0.hex_60.Thm_GlobalTheory_CompanionTheory_ConeCech_aL_cocycle
-- name    : GlobalTheory.CompanionTheory.ConeCech.aL_cocycle
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:49:54.427823+00:00
-- url     : https://prove2.me/theorems/d0601d6c-05e3-5b15-b849-118992dafbb6
-- title:
--   Cone Cech: a L cocycle
-- statement:
--   The Cone Cech construction uses the a L cocycle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CechDOneZero.lean#L72-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CechDOneZero.lean#L72-L127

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

theorem GlobalTheory.CompanionTheory.ConeCech.aL_cocycle {p : ℕ} (β : Fin (p + 2) → Co A 1) :
    ∑ j : Fin (p + 2), (-1 : ℤ) ^ (j : ℕ) • aL A (β ∘ j.succAbove) = 0 := by sorry
