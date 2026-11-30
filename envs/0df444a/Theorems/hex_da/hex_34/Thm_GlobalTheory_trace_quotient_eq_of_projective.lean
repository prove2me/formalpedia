-- Prove2me | Theorems.hex_da.hex_34.Thm_GlobalTheory_trace_quotient_eq_of_projective
-- name    : GlobalTheory.trace_quotient_eq_of_projective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:45:31.006225+00:00
-- url     : https://prove2.me/theorems/da3409f9-f18f-4741-a033-0653192f135a
-- title:
--   Global Theory: trace quotient eq of projective
-- statement:
--   The Global Theory construction uses the trace quotient eq of projective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TraceQuotientEqOfProjective.lean#L9-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TraceQuotientEqOfProjective.lean#L9-L47

import Mathlib
import Definitions.hex_4f.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TraceQuotientEqOfProjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open IsLocalRing Module nonZeroDivisors IsLocalization.AtPrime
attribute [local instance] Ideal.Quotient.field

theorem GlobalTheory.trace_quotient_eq_of_projective (R S : Type) [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [CommRing S] [IsDomain S] [IsIntegrallyClosed S] [Algebra R S]
    [Module.IsTorsionFree R S] [Module.Finite R S] [Module.Projective R S] (p : Ideal R)
    [p.IsMaximal] (x : S) :
    Algebra.trace (R ⧸ p) (S ⧸ p.map (algebraMap R S)) (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk p (Algebra.intTrace R S x) := by sorry
