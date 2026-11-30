-- Prove2me | Theorems.hex_ad.hex_01.Thm_OAI_EntropyRateDimension_Windows_multiples_disjoint
-- name    : OAI.EntropyRateDimension.Windows.multiples_disjoint
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T04:32:57.227694+00:00
-- url     : https://prove2.me/theorems/ad0166fd-afe8-4fc0-bf46-f0fe8452d42b
-- title:
--   Consecutive blocks of equal length are disjoint
-- statement:
--   For natural numbers $n$ and $j\ne k$, the blocks
--   $$
--   [jn,\ jn+n)\qquad\text{and}\qquad[kn,\ kn+n)
--   $$
--   are disjoint sets of natural numbers.
--
--   So the blocks of length $n$ starting at multiples of $n$ partition an initial segment.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/MeasureTheory/SelfSimilar/Windows.lean#L31-L43

import Mathlib
import Definitions.hex_8d.hex_be.Def_SelfSimilar
import Definitions.hex_ea.hex_a1.Def_OAI_MeasureTheory_SelfSimilar_Basic
import Definitions.hex_46.hex_f6.Def_OAI_MeasureTheory_SelfSimilar_FiniteEntropy
import Definitions.hex_05.hex_3b.Def_OAI_MeasureTheory_SelfSimilar_FiniteDistribution
import Definitions.hex_f0.hex_16.Def_OAI_MeasureTheory_SelfSimilar_MeasureEntropy
import Definitions.hex_53.hex_8f.Def_OAI_MeasureTheory_SelfSimilar_RandomGrid
import Definitions.hex_9c.hex_5a.Def_OAI_MeasureTheory_SelfSimilar_Boundary
import Definitions.hex_94.hex_34.Def_OAI_MeasureTheory_SelfSimilar_TranslationGain
import Definitions.hex_3e.hex_ec.Def_OAI_MeasureTheory_SelfSimilar_FairPairs
import Definitions.hex_e5.hex_0d.Def_OAI_MeasureTheory_SelfSimilar_ProductLaw
import Definitions.hex_d3.hex_09.Def_OAI_MeasureTheory_SelfSimilar_GridCoupling
import Definitions.hex_66.hex_8b.Def_OAI_MeasureTheory_SelfSimilar_FiniteRefinement
import Definitions.hex_1d.hex_7e.Def_OAI_MeasureTheory_SelfSimilar_SumsetBound

open OAI OAI.EntropyRateDimension
universe uα
open scoped BigOperators ENNReal
open MeasureTheory

theorem OAI.EntropyRateDimension.Windows.multiples_disjoint {n j k : ℕ} (hjk : j ≠ k) :
    Disjoint (Finset.Ico (j * n) (j * n + n)) (Finset.Ico (k * n) (k * n + n)) := by sorry
