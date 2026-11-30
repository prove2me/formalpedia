-- Prove2me | Theorems.hex_b6.hex_55.Thm_GlobalTheory_CompanionTheory_KapUniq_eq_of_unit_smul_combination
-- name    : GlobalTheory.CompanionTheory.KapUniq.eq_of_unit_smul_combination
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:26:08.954773+00:00
-- url     : https://prove2.me/theorems/b655f481-1ab6-5ead-bde1-5e55d9877f4e
-- title:
--   Kap Uniq: eq of unit smul combination
-- statement:
--   The Kap Uniq construction uses the eq of unit smul combination property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealizationUnique.lean#L8-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealizationUnique.lean#L8-L37

import Mathlib
import Definitions.hex_15.hex_35.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_OneSTr
import Definitions.hex_63.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealizationUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module CrystallineSemistableComparison.Pb.Kap
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KapUniq

theorem GlobalTheory.CompanionTheory.KapUniq.eq_of_unit_smul_combination {K B V M : Type*} [Field K] [CommRing B] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [AddCommGroup M] [Module B M]
    (o : K →+* B) (μ : V → M) (c : B) (hc : IsUnit c)
    (hind : ∀ (m : ℕ) (bs : Basis (Fin m) K V) (g : Fin m → B),
      ∑ s, g s • μ (bs s) = 0 → ∀ s, g s = 0)
    (f f' : Dual K V →+ B)
    (hf : ∀ (k : K) (φ : Dual K V), f (k • φ) = o k * f φ)
    (hf' : ∀ (k : K) (φ : Dual K V), f' (k • φ) = o k * f' φ)
    (h : ∀ (m : ℕ) (bs : Basis (Fin m) K V),
      c • ∑ s, (f (bs.coord s) - f' (bs.coord s)) • μ (bs s) = 0) :
    f = f' := by sorry
