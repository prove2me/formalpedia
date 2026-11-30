-- Prove2me | Theorems.hex_9e.hex_15.Thm_GlobalTheory_CompanionTheory_FrobPairing_T_smul
-- name    : GlobalTheory.CompanionTheory.FrobPairing.T_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:39:32.732742+00:00
-- url     : https://prove2.me/theorems/9e15b1d9-980d-4fad-88e1-1ef83cdf4fab
-- title:
--   Frob Pairing: T smul
-- statement:
--   The Frob Pairing construction uses the T smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TracePairingSmulLeft.lean#L8-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TracePairingSmulLeft.lean#L8-L18

import Mathlib
import Definitions.hex_8b.hex_43.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_PsiApply
import Definitions.hex_3a.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TracePairingSmulLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct CrystallineSemistableComparison.Pb.Psi
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FrobPairing

theorem GlobalTheory.CompanionTheory.FrobPairing.T_smul {W A C₀ : Type} [CommRing W] [CommRing A] [CommRing C₀] [Algebra W A]
    {K₀ : Type} [Field K₀] [Algebra W K₀] {L : Type 1} [AddCommGroup L] [Module W L]
    (c : A →+* C₀) (k : K₀ →+* C₀) (hk : ∀ w : W, k (algebraMap W K₀ w) = c (algebraMap W A w))
    (f : Module.Dual K₀ (K₀ ⊗[W] L)) (a : A) (z : A ⊗[W] L) :
    T c k hk f (a • z) = c a * T c k hk f z := by sorry
