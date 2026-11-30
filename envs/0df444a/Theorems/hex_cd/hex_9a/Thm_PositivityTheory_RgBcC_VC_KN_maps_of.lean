-- Prove2me | Theorems.hex_cd.hex_9a.Thm_PositivityTheory_RgBcC_VC_KN_maps_of
-- name    : PositivityTheory.RgBcC.VC.KN.maps_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:24:07.939768+00:00
-- url     : https://prove2.me/theorems/cd9a8f5a-502b-52b2-b9b6-23a9c4838560
-- title:
--   KN: maps of
-- statement:
--   The KN construction uses the maps of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/GelfandFlags/KerNIdB.lean#L54-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/GelfandFlags/KerNIdB.lean#L54-L59

import Definitions.hex_37.hex_d2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GelfandFlags_KerNIdA
import Definitions.hex_30.hex_63.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GelfandFlags_KerNIdB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.VC PositivityTheory.RgBcC.VC.KN
open PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}

theorem PositivityTheory.RgBcC.VC.KN.maps_of {W₁ W₂ : Submodule ℂ (Fin n → ℂ)} (hW : W₁ ≤ W₂) {N : Subgroup (G n)}
    (hN : (N : Set (G n)) = nilSet W₁ W₂) (u : N) :
    W₁.map (Matrix.mulVecLin (u : G n).val) = W₁ ∧ W₂.map (Matrix.mulVecLin (u : G n).val) = W₂ := by sorry
