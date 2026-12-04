-- Prove2me | Theorems.hex_5f.hex_1e.Thm_P2M_Formalism_L2_SG_NGCut_NormalVectorPairings_X__le_UUE_0b6f2168374f
-- name    : P2M_Formalism_L2_SG_NGCut_NormalVectorPairings_X__le_UUE_0b6f2168374f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T22:49:42.49274+00:00
-- url     : https://prove2.me/theorems/5f1e88ec-c9c9-523a-9839-6a88a533f04f
-- title:
--   P2 M Formalism L2 SG NGCut Normal Vector Pairings X  le UUE 0b6f2168374f: P2 M Formalism L2 SG NGCut Normal Vector Pairings X  le UUE 0b6f2168374f
-- statement:
--   The P2 M Formalism L2 SG NGCut Normal Vector Pairings X  le UUE 0b6f2168374f construction uses the P2 M Formalism L2 SG NGCut Normal Vector Pairings X  le UUE 0b6f2168374f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/YvMemUUE.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/YvMemUUE.lean#L17-L19

import Mathlib
import Definitions.hex_79.hex_73.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeadingMinorEqPointMinor
import Definitions.hex_38.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_YvMemUUE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module
open Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.BasicNotions Formalism.L2.SG.TermOp
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut Formalism.L2.SG.NGCut.NormalVectorPairings
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}

theorem P2M_Formalism_L2_SG_NGCut_NormalVectorPairings_X__le_UUE_0b6f2168374f (Λ : Submodule (NumberField.RingOfIntegers E) S.V) (hΛ : Submodule.IsLattice E Λ)
    (F : LFlag S r T) (F' : LFlag S r T') (hL : IsLift Λ F) (hL' : IsLift Λ F') : F'.fl.X ≤ UUE Λ F F' := by sorry

alias «Formalism».«L2».«SG».«NGCut».«NormalVectorPairings».«X'_le_UUE» := P2M_Formalism_L2_SG_NGCut_NormalVectorPairings_X__le_UUE_0b6f2168374f
