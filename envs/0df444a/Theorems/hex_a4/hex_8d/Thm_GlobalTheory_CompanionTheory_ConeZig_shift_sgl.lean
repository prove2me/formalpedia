-- Prove2me | Theorems.hex_a4.hex_8d.Thm_GlobalTheory_CompanionTheory_ConeZig_shift_sgl
-- name    : GlobalTheory.CompanionTheory.ConeZig.shift_sgl
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:52:28.338231+00:00
-- url     : https://prove2.me/theorems/a48de802-3ec8-5080-9ba6-ef0e2aed5985
-- title:
--   Cone Zig: shift sgl
-- statement:
--   The Cone Zig construction uses the shift sgl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeZigzagCompat.lean#L38-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeZigzagCompat.lean#L38-L53

import Mathlib
import Definitions.hex_44.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_CechDefs
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_9b.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DvMemOf
import Definitions.hex_45.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeZigzagCompat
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
universe w
variable {R : Type} [CommRing R]
variable {K : DCx.{w} R} (B : ∀ p q, K.X p q →ₗ[R] K.X (p + 1) (q + 1))

theorem GlobalTheory.CompanionTheory.ConeZig.shift_sgl (p q : ℕ) (x : K.X p q) :
    shift B (K.sgl p q x) = (-1 : ℤ) ^ q • K.sgl (p + 1) (q + 1) (B p q x) := by sorry
