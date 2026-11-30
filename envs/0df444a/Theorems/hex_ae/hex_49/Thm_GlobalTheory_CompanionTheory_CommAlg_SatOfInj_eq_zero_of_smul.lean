-- Prove2me | Theorems.hex_ae.hex_49.Thm_GlobalTheory_CompanionTheory_CommAlg_SatOfInj_eq_zero_of_smul
-- name    : GlobalTheory.CompanionTheory.CommAlg.SatOfInj.eq_zero_of_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:18:42.141475+00:00
-- url     : https://prove2.me/theorems/ae4972ff-09a6-5db2-909c-89a1e9bce616
-- title:
--   Sat Of Inj: eq zero of smul
-- statement:
--   The Sat Of Inj construction uses the eq zero of smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/MemMaxSmulTopIff.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/MemMaxSmulTopIff.lean#L19-L21

import Mathlib
import Definitions.hex_b4.hex_af.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemMaxSmulTopIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped BigOperators ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CommAlg GlobalTheory.CompanionTheory.CommAlg.SatOfInj

theorem GlobalTheory.CompanionTheory.CommAlg.SatOfInj.eq_zero_of_smul {R M : Type} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
    [Module.IsTorsionFree R M] {a : R} (ha : a ≠ 0) {z : M} (h : a • z = 0) : z = 0 := by sorry
