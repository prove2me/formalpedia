-- Prove2me | Theorems.hex_c3.hex_72.Thm_GlobalTheory_finite_quotient_of_integral
-- name    : GlobalTheory.finite_quotient_of_integral
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:50:57.058133+00:00
-- url     : https://prove2.me/theorems/c3724608-981e-5ef0-8115-e8c402d8c900
-- title:
--   Global Theory: finite quotient of integral
-- statement:
--   The Global Theory construction uses the finite quotient of integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsArtinianRingFibQuot.lean#L7-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsArtinianRingFibQuot.lean#L7-L33

import Mathlib
import Definitions.hex_4a.hex_86.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TcoMem
import Definitions.hex_57.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsArtinianRingFibQuot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PD
open GlobalTheory

theorem GlobalTheory.finite_quotient_of_integral {k R S : Type} [Field k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    [Algebra.FiniteType k S] (f : R →ₐ[k] S) (hi : (f : R →+* S).IsIntegral) (I : Ideal S)
    (hc : ∀ r, ∃ c : k, f r - algebraMap k S c ∈ I) : Module.Finite k (S ⧸ I) := by sorry
