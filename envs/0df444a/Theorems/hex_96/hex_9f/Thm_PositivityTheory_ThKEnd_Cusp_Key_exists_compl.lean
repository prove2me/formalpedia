-- Prove2me | Theorems.hex_96.hex_9f.Thm_PositivityTheory_ThKEnd_Cusp_Key_exists_compl
-- name    : PositivityTheory.ThKEnd.Cusp.Key.exists_compl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:02:08.53879+00:00
-- url     : https://prove2.me/theorems/969f159b-b94a-5f00-b454-be3d04ab1b37
-- title:
--   Key: exists compl
-- statement:
--   The Key construction uses the exists compl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/ExistsCond.lean#L14-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/ExistsCond.lean#L14-L51

import Definitions.hex_cd.hex_7a.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_KeyThree
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_e0.hex_55.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_ExistsCond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Cusp PositivityTheory.ThKEnd.Cusp.Key
open scoped Matrix
open Filter Topology ValuativeRel GlobalTheory.SplitFlip GlobalTheory.SplitWeil

theorem PositivityTheory.ThKEnd.Cusp.Key.exists_compl {K : Type} [Field K] {d j : ℕ} (u : Matrix (Fin d) (Fin j) K) (p : Matrix (Fin j) (Fin d) K) (h : p * u = 1) :
    ∃ (e : Fin j → Fin d) (c : GL (Fin d) K), Function.Injective e ∧ (∀ a i, c.1 a (e i) = u a i) ∧
      p * c.1 = (1 : Matrix (Fin d) (Fin d) K).submatrix e id := by sorry
