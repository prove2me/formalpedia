-- Prove2me | Theorems.hex_86.hex_97.Thm_GlobalTheory_CompanionTheory_ConeNoether_exists_homogeneous_relation
-- name    : GlobalTheory.CompanionTheory.ConeNoether.exists_homogeneous_relation
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T23:45:46.955156+00:00
-- url     : https://prove2.me/theorems/8697b2d6-7fef-56be-ab04-6b33add2ced6
-- title:
--   Cone Noether: exists homogeneous relation
-- statement:
--   The Cone Noether construction uses the exists homogeneous relation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NoetherNormalizationHomogeneous.lean#L86-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NoetherNormalizationHomogeneous.lean#L86-L103

import Mathlib
import Definitions.hex_3c.hex_a1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsTailMore
import Definitions.hex_56.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NoetherNormalizationHomogeneous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MvPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeNoether

theorem GlobalTheory.CompanionTheory.ConeNoether.exists_homogeneous_relation {K σ ι : Type*} [Field K] (I : Ideal (MvPolynomial σ K))
    (hI : ∀ f ∈ I, ∀ n : ℕ, homogeneousComponent n f ∈ I) (l : ι → MvPolynomial σ K)
    (hl : ∀ i, (l i).IsHomogeneous 1)
    (h : ¬ AlgebraicIndependent K fun i => Ideal.Quotient.mk I (l i)) :
    ∃ (d : ℕ) (F : MvPolynomial ι K), F ≠ 0 ∧ F.IsHomogeneous d ∧ aeval l F ∈ I := by sorry
