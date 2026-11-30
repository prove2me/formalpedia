-- Prove2me | Theorems.hex_b2.hex_94.Thm_GlobalTheory_CompanionTheory_ConeZig_d_val
-- name    : GlobalTheory.CompanionTheory.ConeZig.d_val
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T21:29:28.856905+00:00
-- url     : https://prove2.me/theorems/b294a9b4-28d2-5e34-a1f6-d97cf21ae8ef
-- title:
--   Cone Zig: d val
-- statement:
--   The Cone Zig construction uses the d val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Mk2EqZeroIffMemS.lean#L38-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Mk2EqZeroIffMemS.lean#L38-L45

import Mathlib
import Definitions.hex_44.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_CechDefs
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_9b.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DvMemOf
import Definitions.hex_45.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeZigzagCompat
import Definitions.hex_9a.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NegOneSmulCancel
import Definitions.hex_4d.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Mk2EqZeroIffMemS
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeZig
variable {R : Type} [CommRing R] {D : Type 1} [Category.{0} D] {A : D ⥤ CommAlgCat.{0} R} (a b : IdF A)
variable {a b}

theorem GlobalTheory.CompanionTheory.ConeZig.d_val {q : ℕ} (f : CH.Cn (sq a b) q) (x : CH.Cn (CH.modF A) q)
    (h : ∀ s, vl a b _ (f s) = mk2 b _ (x s)) (s : ComposableArrows D (q + 1)) :
    vl a b _ (CH.d _ q f s) = mk2 b _ (CH.d _ q x s) := by sorry
