-- Prove2me | Theorems.hex_92.hex_a2.Thm_GlobalTheory_CompanionTheory_TraceJac_exists_prime_dvd_not_unit
-- name    : GlobalTheory.CompanionTheory.TraceJac.exists_prime_dvd_not_unit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:06:09.804342+00:00
-- url     : https://prove2.me/theorems/92a24379-bb22-4b38-a350-b06d9e771539
-- title:
--   Trace Jac: exists prime dvd not unit
-- statement:
--   The Trace Jac construction uses the exists prime dvd not unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsPrimeDvdNotUnit.lean#L7-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsPrimeDvdNotUnit.lean#L7-L21

import Mathlib
import Definitions.hex_2b.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPderivNotDvd
import Definitions.hex_f9.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPrimeDvdNotUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TraceJac

theorem GlobalTheory.CompanionTheory.TraceJac.exists_prime_dvd_not_unit {P A : Type*} [CommRing P] [IsDomain P]
    [UniqueFactorizationMonoid P] [CommRing A] (φ : P →+* A) (g : P) (hg : g ≠ 0)
    (h : ¬ IsUnit (φ g)) : ∃ π, Prime π ∧ π ∣ g ∧ ¬ IsUnit (φ π) := by sorry
