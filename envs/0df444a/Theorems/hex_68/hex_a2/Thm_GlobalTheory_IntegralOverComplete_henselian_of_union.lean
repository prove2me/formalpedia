-- Prove2me | Theorems.hex_68.hex_a2.Thm_GlobalTheory_IntegralOverComplete_henselian_of_union
-- name    : GlobalTheory.IntegralOverComplete.henselian_of_union
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T17:20:45.294086+00:00
-- url     : https://prove2.me/theorems/68a2f430-7ee4-4907-8f87-bee1d617a148
-- title:
--   Integral Over Complete: henselian of union
-- statement:
--   The Integral Over Complete construction uses the henselian of union property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/HenselianIUnionCompleteOfIntegralOverCompleteDvr.lean#L55-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/HenselianIUnionCompleteOfIntegralOverCompleteDvr.lean#L55-L80

import Mathlib
import Definitions.hex_86.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompleteDvrFiniteSubalgebra
import Definitions.hex_c6.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HenselianIUnionCompleteOfIntegralOverCompleteDvr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open GlobalTheory.IntegralOverComplete
open IsLocalRing Polynomial

theorem GlobalTheory.IntegralOverComplete.henselian_of_union (W R : Type) [CommRing W] [CommRing R] [IsLocalRing R] [Algebra W R]
    (h : ∀ s : Finset R, ∃ (W' : Subalgebra W R) (_ : IsLocalRing W'), (↑s : Set R) ⊆ W' ∧
      IsAdicComplete (maximalIdeal W') W' ∧ IsLocalHom W'.val.toRingHom) :
    HenselianLocalRing R := by sorry
