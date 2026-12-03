-- Prove2me | Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
-- name    : GlobalTheory.SheafPull.closedEquiv_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T07:44:19.447748+00:00
-- url     : https://prove2.me/theorems/b01d2323-97e1-4c30-a515-1d6047493cd2
-- title:
--   Sheaf Pull: closed Equiv apply
-- statement:
--   The Sheaf Pull construction uses the closed Equiv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/PushComparisonBijectiveOfIsClosedEmbedding.lean#L289-L291
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/PushComparisonBijectiveOfIsClosedEmbedding.lean#L289-L291

import Mathlib
import Definitions.hex_d1.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_FreeYonedaHomEquivFreeToPullbackComp
import Definitions.hex_df.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_PushComparisonBijectiveOfIsClosedEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Abelian Opposite Limits TopologicalSpace
universe w w' w'' u
noncomputable section
open GlobalTheory
open GlobalTheory.SheafPull
open SheafLES Flasque
variable {X Y : TopCat.{u}}
variable [HasExt.{w} (AbSheaf X)] [HasExt.{w'} (AbSheaf Y)]
variable (f : Y ⟶ X)
variable {f}

theorem GlobalTheory.SheafPull.closedEquiv_apply (hf : Topology.IsClosedEmbedding f) (G : AbSheaf Y) (n : ℕ)
    (V : Opens X) (x : Sheaf.H'.{w} ((push f).obj G) n V) :
    closedEquiv.{w, w'} hf G n V x = pushComparison.{w, w'} f G n V x := by sorry

attribute [defeq] GlobalTheory.SheafPull.closedEquiv_apply
