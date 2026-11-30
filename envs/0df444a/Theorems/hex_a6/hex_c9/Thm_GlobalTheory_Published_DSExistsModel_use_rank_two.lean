-- Prove2me | Theorems.hex_a6.hex_c9.Thm_GlobalTheory_Published_DSExistsModel_use_rank_two
-- name    : GlobalTheory.Published.DSExistsModel.use_rank_two
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:56:27.867134+00:00
-- url     : https://prove2.me/theorems/a6c90c42-217f-5d02-a5d8-55c7163dc094
-- title:
--   DSExists Model: use rank two
-- statement:
--   The DSExists Model construction uses the use rank two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/LowestRankThree.lean#L206-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/LowestRankThree.lean#L206-L216

import Mathlib
import Definitions.hex_9d.hex_eb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqExistsIffDsExists_9f0bd1a8d54ec461
import Definitions.hex_db.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RhoCompactTwiceEqOfSignBlockOrdered
import Definitions.hex_24.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LowestRankThree_f0832d4281715cd2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL
noncomputable section
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.DSExistsModel

theorem GlobalTheory.Published.DSExistsModel.use_rank_two (h : DiscreteSeriesUpqExists) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (σ : Matrix (Fin 2) (Fin 2) ℂ → (H →L[ℂ] H)), IsSqIntOn ![true, false] σ ∧
      ∃ S : Submodule ℂ H, IsKTypeOf ![true, false] σ ![1, -1] S := by sorry
