-- Prove2me | Theorems.hex_b3.hex_48.Thm_GlobalTheory_SUVol_image_suExp_mem_nhds
-- name    : GlobalTheory.SUVol.image_suExp_mem_nhds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:55:06.455329+00:00
-- url     : https://prove2.me/theorems/b348b343-57a4-5244-b3a1-108da2787cd7
-- title:
--   SUVol: image su Exp mem nhds
-- statement:
--   The SUVol construction uses the image su Exp mem nhds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDensityOfImmersion.lean#L178-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDensityOfImmersion.lean#L178-L212

import Mathlib
import Definitions.hex_da.hex_f8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsCompactDualHaar_372789bc53a272b8
import Definitions.hex_1a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyCompactDualHaar
import Definitions.hex_ac.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousMatExp
import Definitions.hex_2a.hex_26.Def_ReciprocityTheory_GeometryOfNumbers_PluriharmonicAnalysis_LogDetSt
import Definitions.hex_8f.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDensityOfImmersion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SUVol
open MeasureTheory Filter Topology Matrix Metric Set
open scoped ENNReal NNReal
variable {ι : Type} {r : ℕ} {H : ι → Matrix (Fin r) (Fin r) ℂ}

theorem GlobalTheory.SUVol.image_suExp_mem_nhds [Fintype ι] (hH : ∀ i, (H i).det ≠ 0) {U : Set (suLie H)} (hU : U ∈ 𝓝 0) :
    suExp hH '' U ∈ 𝓝 (1 : suGrp H) := by sorry
