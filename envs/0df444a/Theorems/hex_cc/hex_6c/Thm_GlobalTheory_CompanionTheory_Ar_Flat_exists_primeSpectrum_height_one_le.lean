-- Prove2me | Theorems.hex_cc.hex_6c.Thm_GlobalTheory_CompanionTheory_Ar_Flat_exists_primeSpectrum_height_one_le
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.exists_primeSpectrum_height_one_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:46:11.571807+00:00
-- url     : https://prove2.me/theorems/cc6c2811-acc8-5203-b60e-3a7c2542caec
-- title:
--   Flat: exists prime Spectrum height one le
-- statement:
--   The Flat construction uses the exists prime Spectrum height one le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SurjectiveOfDualHomomorphismKernelKilled.lean#L21-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SurjectiveOfDualHomomorphismKernelKilled.lean#L21-L31

import Mathlib
import Definitions.hex_aa.hex_92.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SurjectiveOfDualHomomorphismKernelKilled
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat

theorem GlobalTheory.CompanionTheory.Ar.Flat.exists_primeSpectrum_height_one_le {A : Type*} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] {a : A} (ha : a ≠ 0) (P : PrimeSpectrum A) (hP : a ∈ P.asIdeal) :
    ∃ Q : PrimeSpectrum A, a ∈ Q.asIdeal ∧ Q.asIdeal.height = 1 ∧ Q ≤ P := by sorry
