-- Prove2me | Theorems.hex_a6.hex_86.Thm_GlobalTheory_SheafPull_pushComparison_map
-- name    : GlobalTheory.SheafPull.pushComparison_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T07:59:43.364897+00:00
-- url     : https://prove2.me/theorems/a6866b01-7eac-477e-91e1-c1e7e88252eb
-- title:
--   Sheaf Pull: push Comparison map
-- statement:
--   The Sheaf Pull construction uses the push Comparison map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/PushComparisonBijectiveOfIsClosedEmbedding.lean#L175-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/PushComparisonBijectiveOfIsClosedEmbedding.lean#L175-L180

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

theorem GlobalTheory.SheafPull.pushComparison_map {G G' : AbSheaf Y} (t : G ⟶ G') (n : ℕ) (V : Opens X)
    (x : Sheaf.H'.{w} ((push f).obj G) n V) :
    pushComparison.{w, w'} f G' n V (map ((push f).map t) n V x) =
      map t n _ (pushComparison.{w, w'} f G n V x) := by sorry
