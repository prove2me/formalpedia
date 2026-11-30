-- Prove2me | Theorems.hex_8c.hex_9f.Thm_GlobalTheory_CompanionTheory_KapRho_semilinear_eq_sum_coord
-- name    : GlobalTheory.CompanionTheory.KapRho.semilinear_eq_sum_coord
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:26:07.132193+00:00
-- url     : https://prove2.me/theorems/8c9f0fb9-9508-5063-9dce-6a1b7590af46
-- title:
--   Kap Rho: semilinear eq sum coord
-- statement:
--   The Kap Rho construction uses the semilinear eq sum coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealizationCupProduct.lean#L10-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealizationCupProduct.lean#L10-L20

import Mathlib
import Definitions.hex_15.hex_35.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_OneSTr
import Definitions.hex_df.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealizationCupProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CrystallineSemistableComparison.Pb.Kap
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KapRho

theorem GlobalTheory.CompanionTheory.KapRho.semilinear_eq_sum_coord {K B : Type*} {V : Type*} [Field K] [CommRing B] [AddCommGroup V]
    [Module K V] (o : K →+* B) (f : Module.Dual K V →+ B)
    (hf : ∀ (k : K) φ, f (k • φ) = o k * f φ) {m : ℕ} (bs : Module.Basis (Fin m) K V)
    (φ : Module.Dual K V) : f φ = ∑ s, f (bs.coord s) * o (φ (bs s)) := by sorry
