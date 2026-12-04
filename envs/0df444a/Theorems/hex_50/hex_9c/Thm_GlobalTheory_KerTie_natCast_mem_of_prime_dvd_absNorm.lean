-- Prove2me | Theorems.hex_50.hex_9c.Thm_GlobalTheory_KerTie_natCast_mem_of_prime_dvd_absNorm
-- name    : GlobalTheory.KerTie.natCast_mem_of_prime_dvd_absNorm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T15:21:38.467334+00:00
-- url     : https://prove2.me/theorems/509c310d-7770-5cf6-846c-7f3e280c9c63
-- title:
--   Ker Tie: nat Cast mem of prime dvd abs Norm
-- statement:
--   The Ker Tie construction uses the nat Cast mem of prime dvd abs Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NatCastMemOfPrimeDvdAbsNorm.lean#L8-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NatCastMemOfPrimeDvdAbsNorm.lean#L8-L23

import Mathlib
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_e8.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NatCastMemOfPrimeDvdAbsNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.L2.DIV Classical
open GlobalTheory GlobalTheory.KerTie

theorem GlobalTheory.KerTie.natCast_mem_of_prime_dvd_absNorm {E : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E)) {q : ℕ}
    (hq : q.Prime) (h : q ∣ Ideal.absNorm P.asIdeal) : (q : 𝓞 E) ∈ P.asIdeal := by sorry
