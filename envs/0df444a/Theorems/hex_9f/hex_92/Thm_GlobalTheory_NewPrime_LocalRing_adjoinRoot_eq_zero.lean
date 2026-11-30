-- Prove2me | Theorems.hex_9f.hex_92.Thm_GlobalTheory_NewPrime_LocalRing_adjoinRoot_eq_zero
-- name    : GlobalTheory.NewPrime.LocalRing.adjoinRoot_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:02:28.499974+00:00
-- url     : https://prove2.me/theorems/9f927fdd-e01b-5375-a96c-4e69f817e353
-- title:
--   Local Ring: adjoin Root eq zero
-- statement:
--   The Local Ring construction uses the adjoin Root eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFiniteLocalRingPolyDividesVarPow.lean#L36-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFiniteLocalRingPolyDividesVarPow.lean#L36-L48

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

theorem GlobalTheory.NewPrime.LocalRing.adjoinRoot_eq_zero {R : Type} [CommRing R] {g : R[X]} (hg : g.Monic) {j : ℕ}
    (hj : j < g.natDegree) {r : R} (h : AdjoinRoot.of g r * AdjoinRoot.root g ^ j = 0) : r = 0 := by sorry
