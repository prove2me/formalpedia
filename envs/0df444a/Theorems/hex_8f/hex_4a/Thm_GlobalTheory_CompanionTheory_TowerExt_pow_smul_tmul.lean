-- Prove2me | Theorems.hex_8f.hex_4a.Thm_GlobalTheory_CompanionTheory_TowerExt_pow_smul_tmul
-- name    : GlobalTheory.CompanionTheory.TowerExt.pow_smul_tmul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:49:15.486779+00:00
-- url     : https://prove2.me/theorems/8f4a9d8b-9448-58a3-8f89-a30514a58cc6
-- title:
--   Tower Ext: pow smul tmul
-- statement:
--   The Tower Ext construction uses the pow smul tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FlatBaseChangeLimitSystem.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FlatBaseChangeLimitSystem.lean#L13-L17

import Mathlib
import Definitions.hex_14.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_TwistedRepresentations_Tens
import Definitions.hex_eb.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdicCompleteTensorFiniteStatement
import Definitions.hex_34.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatBaseChangeLimitSystem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct CrystallineSemistableComparison CrystallineSemistableComparison.Tw
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TowerExt
variable {W : Type} [CommRing W] (l : ℕ) {A : Type} [CommRing A] [Algebra W A]
  {M : Type*} [AddCommGroup M] [Module W M]

theorem GlobalTheory.CompanionTheory.TowerExt.pow_smul_tmul (n : ℕ) (a : A) (m : M) :
    ((l : A) ^ n) • (a ⊗ₜ[W] m) = a ⊗ₜ[W] (((l : W) ^ n) • m) := by sorry
