-- Prove2me | Theorems.hex_72.hex_21.Thm_GlobalTheory_EtaleSpreadReg_isRegularLocalRing_atPrime
-- name    : GlobalTheory.EtaleSpreadReg.isRegularLocalRing_atPrime
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:08:33.121884+00:00
-- url     : https://prove2.me/theorems/72211cc4-2df1-4708-b312-ec3b48ecf556
-- title:
--   Etale Spread Reg: is Regular Local Ring at Prime
-- statement:
--   The Etale Spread Reg construction uses the is Regular Local Ring at Prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualHopfOrderGaussSum.lean#L72-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualHopfOrderGaussSum.lean#L72-L93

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

theorem GlobalTheory.EtaleSpreadReg.isRegularLocalRing_atPrime :
    ∀ (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    (EA : Type) [CommRing EA] [Algebra (Polynomial A) EA] [Algebra A EA]
    [IsScalarTower A (Polynomial A) EA] [Algebra.Etale (Polynomial A) EA]
    (QA : Ideal EA) [QA.IsPrime] (P : Ideal (Localization.AtPrime QA)) [P.IsPrime],
    (P.comap (algebraMap A (Localization.AtPrime QA))).height ≤ 1 →
    IsRegularLocalRing (Localization.AtPrime P) := by sorry
