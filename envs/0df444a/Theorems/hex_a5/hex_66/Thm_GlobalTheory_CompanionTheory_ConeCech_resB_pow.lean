-- Prove2me | Theorems.hex_a5.hex_66.Thm_GlobalTheory_CompanionTheory_ConeCech_resB_pow
-- name    : GlobalTheory.CompanionTheory.ConeCech.resB_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:49:57.329141+00:00
-- url     : https://prove2.me/theorems/a5660cc1-e29a-521f-85d7-7147d6a07833
-- title:
--   Cone Cech: res B pow
-- statement:
--   The Cone Cech construction uses the res B pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CechDOneZero.lean#L195-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CechDOneZero.lean#L195-L202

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
variable {C : Type 1} [Category.{0} C] (A : C ⥤ CommAlgCat.{0} R) {U V : ObjectProperty C}

theorem GlobalTheory.CompanionTheory.ConeCech.resB_pow (h : V ≤ U) (z : Co (U.ι ⋙ A) 2) (k : ℕ) :
    resB A h (cupPowC (U.ι ⋙ A) z k) = cupPowC (V.ι ⋙ A) (resB A h z) k := by sorry
