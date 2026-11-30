-- Prove2me | Theorems.hex_85.hex_69.Thm_GlobalTheory_CompanionTheory_FrobPsi_T_lTensor
-- name    : GlobalTheory.CompanionTheory.FrobPsi.T_lTensor
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:52:49.495218+00:00
-- url     : https://prove2.me/theorems/8569ab26-dbdf-4e77-9584-6512bff605d3
-- title:
--   Frob Psi: T l Tensor
-- statement:
--   The Frob Psi construction uses the T l Tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TracePairingLTensorNaturality.lean#L8-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TracePairingLTensorNaturality.lean#L8-L19

import Mathlib
import Definitions.hex_8b.hex_43.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_PsiApply
import Definitions.hex_2e.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TracePairingLTensorNaturality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct CrystallineSemistableComparison.Pb.Psi
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FrobPsi

theorem GlobalTheory.CompanionTheory.FrobPsi.T_lTensor {W A C₀ : Type} [CommRing W] [CommRing A] [CommRing C₀] [Algebra W A]
    {K₀ : Type} [Field K₀] [Algebra W K₀] {L : Type 1} [AddCommGroup L] [Module W L]
    (c : A →+* C₀) (k : K₀ →+* C₀)
    (hk : ∀ w : W, k (algebraMap W K₀ w) = c (algebraMap W A w))
    {L' : Type 1} [AddCommGroup L'] [Module W L'] (g : L' →ₗ[W] L)
    (f : Module.Dual K₀ (K₀ ⊗[W] L)) (z : A ⊗[W] L') :
    T c k hk f (LinearMap.lTensor A g z) = T c k hk (f ∘ₗ g.baseChange K₀) z := by sorry
