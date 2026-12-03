-- Prove2me | Theorems.hex_5a.hex_7b.Thm_GlobalTheory_CompanionTheory_ConeNoether_homogeneousComponent_aeval
-- name    : GlobalTheory.CompanionTheory.ConeNoether.homogeneousComponent_aeval
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T23:45:46.483959+00:00
-- url     : https://prove2.me/theorems/5a7b4bc2-7eb9-551c-8511-6e9828c25562
-- title:
--   Cone Noether: homogeneous Component aeval
-- statement:
--   The Cone Noether construction uses the homogeneous Component aeval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NoetherNormalizationHomogeneous.lean#L70-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NoetherNormalizationHomogeneous.lean#L70-L84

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

theorem GlobalTheory.CompanionTheory.ConeNoether.homogeneousComponent_aeval {K σ ι : Type*} [Field K] (l : ι → MvPolynomial σ K)
    (hl : ∀ i, (l i).IsHomogeneous 1) (F : MvPolynomial ι K) (n : ℕ) :
    homogeneousComponent n (aeval l F) = aeval l (homogeneousComponent n F) := by sorry
