-- Prove2me | Theorems.hex_ae.hex_e6.Thm_GlobalTheory_EtaleSpreadReg_isRegularLocalRing_polynomial_atPrime
-- name    : GlobalTheory.EtaleSpreadReg.isRegularLocalRing_polynomial_atPrime
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:54:12.151844+00:00
-- url     : https://prove2.me/theorems/aee6be2f-eb0f-4c83-9976-4211e3e1ec18
-- title:
--   Etale Spread Reg: is Regular Local Ring polynomial at Prime
-- statement:
--   The Etale Spread Reg construction uses the is Regular Local Ring polynomial at Prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualHopfOrderGaussSum.lean#L18-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualHopfOrderGaussSum.lean#L18-L42

import Mathlib
import Definitions.hex_6f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualHopfOrderGaussSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open GlobalTheory GlobalTheory.EtaleSpreadReg

theorem GlobalTheory.EtaleSpreadReg.isRegularLocalRing_polynomial_atPrime (A : Type*) [CommRing A] (Q₀ : Ideal A[X])
    [Q₀.IsPrime] [IsRegularRing (Localization.AtPrime (Q₀.under A))] :
    IsRegularLocalRing (Localization.AtPrime Q₀) := by sorry
