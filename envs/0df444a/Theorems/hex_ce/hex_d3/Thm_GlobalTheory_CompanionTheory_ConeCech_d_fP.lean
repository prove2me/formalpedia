-- Prove2me | Theorems.hex_ce.hex_d3.Thm_GlobalTheory_CompanionTheory_ConeCech_d_fP
-- name    : GlobalTheory.CompanionTheory.ConeCech.d_fP
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:50:39.000402+00:00
-- url     : https://prove2.me/theorems/ced35ec4-d603-5ffe-bbc2-849492b71ff2
-- title:
--   Cone Cech: d f P
-- statement:
--   The Cone Cech construction uses the d f P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CechDOneZero.lean#L159-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CechDOneZero.lean#L159-L164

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

theorem GlobalTheory.CompanionTheory.ConeCech.d_fP (z : Co A 2) (hz : CH.d _ 2 z = 0) {p : ℕ} (β : Fin (p + 1) → Co A 1) (hβ : ∀ i, CH.d _ 1 (β i) = z)
    (k q : ℕ) (h : 2 * k + (p + 1) = q) : CH.d _ q (fP A z β k q h) = gP A z β (k + 1) (q + 1) (by omega) := by sorry
