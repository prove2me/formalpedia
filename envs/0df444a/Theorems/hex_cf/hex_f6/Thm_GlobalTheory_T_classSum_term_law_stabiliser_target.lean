-- Prove2me | Theorems.hex_cf.hex_f6.Thm_GlobalTheory_T_classSum_term_law_stabiliser_target
-- name    : GlobalTheory.T.classSum_term_law_stabiliser_target
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:33:42.251274+00:00
-- url     : https://prove2.me/theorems/cff64dfe-0be5-5138-8ba4-39c54cec51b4
-- title:
--   T: class Sum term law stabiliser target
-- statement:
--   The T construction uses the class Sum term law stabiliser target property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ClassSumTermLawStabiliserTargetStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ClassSumTermLawStabiliserTargetStatement.lean#L7-L8

import Mathlib
import Definitions.hex_fe.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassSumTermLawStabiliserTarget
import Definitions.hex_42.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_TopPin
import Definitions.hex_ce.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FormsPin
import Definitions.hex_5e.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassSumTermLawStabiliserTargetStatement
import Theorems.hex_ba.hex_f1.Thm_Formalism_BasicNotions_DGamMink_chTw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker GlobalTheory.KerJ Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.classSum_term_law_stabiliser_target : ∀ (D : D7) (L : SizeData₂ D) (hT : GatTies D) (Gi : G.Inst D L) (Gl : G.LatInst D) (K : G.Consts) (Y : DivX D) (cX : ExtraC) (ex : Extra D L hT Gi Gl K Y cX) (t : KerEntTied ex), ColSide t → ∀ u μ (G : StabDat (D.chTw u μ)), StabPin t u μ G → ∀ i < D.R.m, ∀ c c', ∀ g ∈ G (i + 1) c', TermLaw (t.O u μ) i c c' g := by sorry
