-- Prove2me | Theorems.hex_74.hex_24.Thm_GlobalTheory_SheafPull_pull_id
-- name    : GlobalTheory.SheafPull.pull_id
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T07:54:41.133818+00:00
-- url     : https://prove2.me/theorems/74243000-97c8-513e-9b5b-693f59e9f2c3
-- title:
--   Sheaf Pull: pull id
-- statement:
--   The Sheaf Pull construction uses the pull id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/PushComparisonBijectiveOfIsClosedEmbedding.lean#L347-L362
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/PushComparisonBijectiveOfIsClosedEmbedding.lean#L347-L362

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
variable {X Y Z : TopCat.{u}}
variable [HasExt.{w} (AbSheaf X)] [HasExt.{w'} (AbSheaf Y)] [HasExt.{w''} (AbSheaf Z)]

theorem GlobalTheory.SheafPull.pull_id {F G : AbSheaf X} (φ : F ⟶ G) (n : ℕ) {V W : Opens X} (i : W ⟶ V)
    (x : Sheaf.H'.{w} F n V) :
    pull.{w, w} (𝟙 X) (G := G) φ n (V := V) i x = res G n i (map φ n V x) := by sorry
