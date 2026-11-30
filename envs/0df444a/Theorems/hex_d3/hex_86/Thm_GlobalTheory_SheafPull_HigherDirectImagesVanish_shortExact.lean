-- Prove2me | Theorems.hex_d3.hex_86.Thm_GlobalTheory_SheafPull_HigherDirectImagesVanish_shortExact
-- name    : GlobalTheory.SheafPull.HigherDirectImagesVanish.shortExact
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T07:39:41.62044+00:00
-- url     : https://prove2.me/theorems/d3863d63-f385-5b19-96c3-b0a5e4cd60ca
-- title:
--   Higher Direct Images Vanish: short Exact
-- statement:
--   The Higher Direct Images Vanish construction uses the short Exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/PushComparisonBijectiveOfIsClosedEmbedding.lean#L249-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/PushComparisonBijectiveOfIsClosedEmbedding.lean#L249-L251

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
omit [HasExt.{w} (AbSheaf X)]

theorem GlobalTheory.SheafPull.HigherDirectImagesVanish.shortExact {S : ShortComplex (AbSheaf Y)} (hS : S.ShortExact)
    (h : HigherDirectImagesVanish.{w'} f S.X₁) : (S.map (push f)).ShortExact := by sorry
