-- Prove2me | Theorems.hex_50.hex_d8.Thm_GlobalTheory_HaarOpenEmb_nnreal_smul_cancel
-- name    : GlobalTheory.HaarOpenEmb.nnreal_smul_cancel
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:28:21.66819+00:00
-- url     : https://prove2.me/theorems/50d89b24-1213-5ec4-b596-1fdf89568f39
-- title:
--   Haar Open Emb: nnreal smul cancel
-- statement:
--   The Haar Open Emb construction uses the nnreal smul cancel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AddEquivAddHaarCharEqOfIsOpenEmbeddingRestrict.lean#L9-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AddEquivAddHaarCharEqOfIsOpenEmbeddingRestrict.lean#L9-L18

import Mathlib
import Definitions.hex_23.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulVecCEApply
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_02.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddEquivAddHaarCharEqOfIsOpenEmbeddingRestrict
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Matrix NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.ModuLR
open scoped NNReal ENNReal TensorProduct
open GlobalTheory GlobalTheory.HaarOpenEmb

theorem GlobalTheory.HaarOpenEmb.nnreal_smul_cancel {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [LocallyCompactSpace Y]
    (ρ : Measure Y) [IsFiniteMeasureOnCompacts ρ] [ρ.IsOpenPosMeasure] [Nonempty Y] {a b : ℝ≥0}
    (h : a • ρ = b • ρ) : a = b := by sorry
