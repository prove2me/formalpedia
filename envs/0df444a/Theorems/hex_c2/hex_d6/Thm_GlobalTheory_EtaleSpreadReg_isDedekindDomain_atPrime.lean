-- Prove2me | Theorems.hex_c2.hex_d6.Thm_GlobalTheory_EtaleSpreadReg_isDedekindDomain_atPrime
-- name    : GlobalTheory.EtaleSpreadReg.isDedekindDomain_atPrime
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:54:19.646936+00:00
-- url     : https://prove2.me/theorems/c2d6b11d-b711-492f-bbff-bdb31b40e73b
-- title:
--   Etale Spread Reg: is Dedekind Domain at Prime
-- statement:
--   The Etale Spread Reg construction uses the is Dedekind Domain at Prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualHopfOrderGaussSum.lean#L6-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualHopfOrderGaussSum.lean#L6-L16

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

theorem GlobalTheory.EtaleSpreadReg.isDedekindDomain_atPrime (A : Type*) [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] (p : Ideal A) [p.IsPrime] (hp : p.height ≤ 1) :
    IsDedekindDomain (Localization.AtPrime p) := by sorry
