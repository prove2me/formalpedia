-- Prove2me | Theorems.hex_a2.hex_bd.Thm_GlobalTheory_RootDVR_exists_dvr_pow_eq_prime
-- name    : GlobalTheory.RootDVR.exists_dvr_pow_eq_prime
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:23:52.52599+00:00
-- url     : https://prove2.me/theorems/a2bd2b2e-ed9d-5340-9810-cebebdebc29a
-- title:
--   Root DVR: exists dvr pow eq prime
-- statement:
--   The Root DVR construction uses the exists dvr pow eq prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDvrPowEqPrime.lean#L10-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDvrPowEqPrime.lean#L10-L62

import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_e8.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDiscreteValuationRingAndFiniteResidueFieldValu
import Definitions.hex_76.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvrPowEqPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open GlobalTheory GlobalTheory.Vert GlobalTheory.MixedLocalChains
open NumberField IsDedekindDomain Polynomial
open GlobalTheory GlobalTheory.RootDVR

theorem GlobalTheory.RootDVR.exists_dvr_pow_eq_prime : ∀ (p : ℕ) [Fact p.Prime] (m : ℕ), 1 ≤ m → ∃ (O : Type) (_ : CommRing O)
    (_ : IsDomain O) (_ : IsDiscreteValuationRing O) (_ : CharZero O) (_ : CharP (ResidueField O) p)
    (ϖ : O), ϖ ^ m = p := by sorry
