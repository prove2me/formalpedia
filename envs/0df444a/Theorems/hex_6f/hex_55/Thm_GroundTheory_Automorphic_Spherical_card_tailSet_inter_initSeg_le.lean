-- Prove2me | Theorems.hex_6f.hex_55.Thm_GroundTheory_Automorphic_Spherical_card_tailSet_inter_initSeg_le
-- name    : GroundTheory.Automorphic.Spherical.card_tailSet_inter_initSeg_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T15:27:23.722412+00:00
-- url     : https://prove2.me/theorems/6f55655b-6a60-5bf0-be6e-d91fa83913aa
-- title:
--   Spherical: card tail Set inter init Seg le
-- statement:
--   The Spherical construction uses the card tail Set inter init Seg le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldRecursion.lean#L143-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldRecursion.lean#L143-L167

import Mathlib
import Definitions.hex_ea.hex_ec.Def_GroundTheory_AutomorphicForms_SatakeTriangular
import Definitions.hex_56.hex_72.Def_GroundTheory_AutomorphicForms_MacdonaldRecursion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical
open Finset
variable {n : ℕ}

theorem GroundTheory.Automorphic.Spherical.card_tailSet_inter_initSeg_le {m r : ℕ} (hm : m ≤ n) (hr : r ≤ n) {A S : Finset (Fin n)}
    (hA : A.card = m) (hS : S.card = r) :
    ((tailSet hm).filter (· ∈ initSeg hr)).card ≤ (A.filter (· ∈ S)).card := by sorry
