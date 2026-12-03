-- Prove2me | Theorems.hex_d9.hex_58.Thm_GlobalTheory_CompanionTheory_ConeNoether_prod_pow_lead
-- name    : GlobalTheory.CompanionTheory.ConeNoether.prod_pow_lead
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T23:45:48.823774+00:00
-- url     : https://prove2.me/theorems/d9580fd3-4fa0-5b8f-9075-aa44e2b71bfc
-- title:
--   Cone Noether: prod pow lead
-- statement:
--   The Cone Noether construction uses the prod pow lead property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NoetherNormalizationHomogeneous.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NoetherNormalizationHomogeneous.lean#L10-L15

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

theorem GlobalTheory.CompanionTheory.ConeNoether.prod_pow_lead {R ι : Type*} [CommRing R] (s : Finset ι) (e : ι → ℕ)
    (g : ι → Polynomial R) (c : ι → R) (hd : ∀ i, (g i).natDegree ≤ 1)
    (hc : ∀ i, (g i).coeff 1 = c i) :
    (∏ i ∈ s, g i ^ e i).natDegree ≤ ∑ i ∈ s, e i ∧
      (∏ i ∈ s, g i ^ e i).coeff (∑ i ∈ s, e i) = ∏ i ∈ s, c i ^ e i := by sorry
