-- Prove2me | Theorems.hex_d1.hex_2d.Thm_GlobalTheory_CompanionTheory_ConeNoether_isIntegral_of_homogeneous_relation
-- name    : GlobalTheory.CompanionTheory.ConeNoether.isIntegral_of_homogeneous_relation
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T23:45:46.529383+00:00
-- url     : https://prove2.me/theorems/d12ddc6d-8c02-51af-8416-6fa07c726a1c
-- title:
--   Cone Noether: is Integral of homogeneous relation
-- statement:
--   The Cone Noether construction uses the is Integral of homogeneous relation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NoetherNormalizationHomogeneous.lean#L17-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NoetherNormalizationHomogeneous.lean#L17-L68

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

theorem GlobalTheory.CompanionTheory.ConeNoether.isIntegral_of_homogeneous_relation {K R S ι : Type*} [Field K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] [Algebra R S] [IsScalarTower K R S] [Fintype ι]
    (F : MvPolynomial ι K) {n : ℕ} (hF : F.IsHomogeneous n) (a : ι → K) (ha : eval a F ≠ 0)
    (v : ι → R) (u : S)
    (h0 : aeval (fun i => algebraMap R S (v i) + algebraMap K S (a i) * u) F = 0) :
    IsIntegral R u := by sorry
