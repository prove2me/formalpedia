-- Prove2me | Theorems.hex_9b.hex_68.Thm_GlobalTheory_CompanionTheory_FlatLevel_exists_trivial_of_smul_eq_zero
-- name    : GlobalTheory.CompanionTheory.FlatLevel.exists_trivial_of_smul_eq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T22:57:42.790237+00:00
-- url     : https://prove2.me/theorems/9b68d37b-6359-50ff-85a7-9a05ea977608
-- title:
--   Flat Level: exists trivial of smul eq zero
-- statement:
--   The Flat Level construction uses the exists trivial of smul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FlatWittTowerLevel.lean#L11-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FlatWittTowerLevel.lean#L11-L19

import Mathlib
import Definitions.hex_bd.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_ModFSW
import Definitions.hex_6c.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatWittTowerLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Ls CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.LsG
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FlatLevel

theorem GlobalTheory.CompanionTheory.FlatLevel.exists_trivial_of_smul_eq_zero {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] [Module.Flat A M]
    (f : A) (y : M) (h : f • y = 0) :
    ∃ (n : ℕ) (u : Fin n → A) (v : Fin n → M), y = ∑ j, u j • v j ∧ ∀ j, f * u j = 0 := by sorry
