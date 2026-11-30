-- Prove2me | Theorems.hex_6f.hex_af.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_card_pivotIndex_9efc5db665c7
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_card_pivotIndex_9efc5db665c7
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T03:28:36.21571+00:00
-- url     : https://prove2.me/theorems/6faffdf8-722c-52b8-8911-1e08d4699b5f
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Inter card pivot Index 9efc5db665c7: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Inter card pivot Index 9efc5d
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Inter card pivot Index 9efc5db665c7 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Inter card pivot Index 9efc5db665c7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PFlagMinorsTrdeg.lean#L21-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PFlagMinorsTrdeg.lean#L21-L40

import Mathlib
import Definitions.hex_6a.hex_18.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StFlagMinorsTrdeg
import Definitions.hex_21.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StFlagPivotIdentity
import Definitions.hex_e2.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StFlagPivotAlgIndep
import Definitions.hex_6c.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PFlagMinorsTrdeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open MvPolynomial

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_card_pivotIndex_9efc5db665c7 (n : ℕ) :
    Fintype.card (Σ a : Fin (n - 1), {b : Fin n // (a : ℕ) ≤ b}) = flagDim n + (n - 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«Inter».«card_pivotIndex» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_card_pivotIndex_9efc5db665c7
