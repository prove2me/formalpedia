-- Prove2me | Theorems.hex_97.hex_22.Thm_GlobalTheory_FiniteHermitian_isLocalRing_of_idempotent
-- name    : GlobalTheory.FiniteHermitian.isLocalRing_of_idempotent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:33:01.772719+00:00
-- url     : https://prove2.me/theorems/97228017-de3e-5def-ad15-36039d42b708
-- title:
--   Finite Hermitian: is Local Ring of idempotent
-- statement:
--   The Finite Hermitian construction uses the is Local Ring of idempotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOrthonormalOfFinite.lean#L32-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOrthonormalOfFinite.lean#L32-L38

import Mathlib
import Definitions.hex_56.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsOrthonormalBasisUnimodularHermitianLocalRi
import Definitions.hex_c8.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrthonormalOfFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.FiniteHermitian

theorem GlobalTheory.FiniteHermitian.isLocalRing_of_idempotent {R : Type} [CommRing R] [Finite R] [Nontrivial R]
    (h : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) : IsLocalRing R := by sorry
