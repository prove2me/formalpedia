-- Prove2me | Theorems.hex_83.hex_d3.Thm_GlobalTheory_CompanionTheory_KrullGroupAlg_coeff_mem_of_mem_map
-- name    : GlobalTheory.CompanionTheory.KrullGroupAlg.coeff_mem_of_mem_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:20:36.557295+00:00
-- url     : https://prove2.me/theorems/83d3fdbe-eca6-4d60-ad50-3f2aaa4f26cf
-- title:
--   Krull Group Alg: coeff mem of mem map
-- statement:
--   The Krull Group Alg construction uses the coeff mem of mem map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/EqZeroOfMemMapPow.lean#L8-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/EqZeroOfMemMapPow.lean#L8-L31

import Mathlib
import Definitions.hex_f8.hex_37.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EqZeroOfMemMapPow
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KrullGroupAlg

theorem GlobalTheory.CompanionTheory.KrullGroupAlg.coeff_mem_of_mem_map {R M : Type} [CommRing R] [AddCommGroup M] (I : Ideal R)
    (x : AddMonoidAlgebra R M) (hx : x ∈ Ideal.map (algebraMap R (AddMonoidAlgebra R M)) I)
    (φ : AddMonoidAlgebra R M →ₗ[R] R) : φ x ∈ I := by sorry
