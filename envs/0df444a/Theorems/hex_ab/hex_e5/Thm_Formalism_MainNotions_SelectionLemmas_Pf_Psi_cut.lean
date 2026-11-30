-- Prove2me | Theorems.hex_ab.hex_e5.Thm_Formalism_MainNotions_SelectionLemmas_Pf_Psi_cut
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.Psi_cut
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:41:40.367901+00:00
-- url     : https://prove2.me/theorems/abe518c3-d5d8-5a3c-bc47-e63311c8ca31
-- title:
--   Pf: Psi cut
-- statement:
--   The Pf construction uses the Psi cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/MemColRangeOfLeEntry.lean#L204-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/MemColRangeOfLeEntry.lean#L204-L243

import Definitions.hex_e6.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_KillKcolTau
import Definitions.hex_b7.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_MemColRangeOfLeEntry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {R : Type} [CommRing R] {N r : ℕ}

theorem Formalism.MainNotions.SelectionLemmas.Pf.Psi_cut [NeZero r] {n0 : ℕ} (hN : n0 + r = N) {be : ℤ} {ν : Fin (N + 1) → Fin r → ℤ} (H : PlHyp n0 be ν) :
    Psi R (cutPath n0 ν) (Icut n0 ν) = ∏ c ∈ Finset.Icc 1 be, Kcol R ν c n0 (Finset.univ \ riseA n0 ν c r) := by sorry
