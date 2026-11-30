-- Prove2me | Theorems.hex_9c.hex_e9.Thm_GlobalTheory_NewPrime_LocalRing_exists_truncation
-- name    : GlobalTheory.NewPrime.LocalRing.exists_truncation
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:58:45.706973+00:00
-- url     : https://prove2.me/theorems/9ce944a7-f418-581b-b743-73b7b12207be
-- title:
--   Local Ring: exists truncation
-- statement:
--   The Local Ring construction uses the exists truncation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFiniteLocalRingPolyDividesVarPow.lean#L200-L280
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFiniteLocalRingPolyDividesVarPow.lean#L200-L280

import Mathlib
import Definitions.hex_a1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VecPairApply
import Definitions.hex_78.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFiniteLocalRingPolyDividesVarPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.NewPrime GlobalTheory.NewPrime.LocalRing

theorem GlobalTheory.NewPrime.LocalRing.exists_truncation {R L : Type} [CommRing R] [Finite R] [Field L] (ψ : R →+* L) (π : R)
    (n w N : ℕ) (hn : π ^ n = 0) (hπ : ∀ x, ψ x = 0 → π ∣ x) (P : R[X]) (d : ℕ) (hd : d ≤ w)
    (hP : ψ (P.coeff d) ≠ 0) :
    IsLocalRing (AdjoinRoot (X ^ (N + 1) : R[X])) ∧
      AdjoinRoot.mk (X ^ (N + 1) : R[X]) P ∣ AdjoinRoot.root (X ^ (N + 1) : R[X]) ^ (n * w) := by sorry
