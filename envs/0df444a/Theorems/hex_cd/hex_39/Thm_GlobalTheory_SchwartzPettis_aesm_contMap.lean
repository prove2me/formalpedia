-- Prove2me | Theorems.hex_cd.hex_39.Thm_GlobalTheory_SchwartzPettis_aesm_contMap
-- name    : GlobalTheory.SchwartzPettis.aesm_contMap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:06:06.176408+00:00
-- url     : https://prove2.me/theorems/cd3965c6-c23f-48a3-96d7-bf26ba8658ba
-- title:
--   Schwartz Pettis: aesm cont Map
-- statement:
--   The Schwartz Pettis construction uses the aesm cont Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegral.lean#L11-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegral.lean#L11-L40

import Mathlib
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_50.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open scoped SchwartzMap
open GlobalTheory GlobalTheory.SchwartzPettis

theorem GlobalTheory.SchwartzPettis.aesm_contMap {T K W : Type} [MeasurableSpace T] {μ : Measure T} [TopologicalSpace K] [CompactSpace K]
    [SecondCountableTopology K] [T2Space K] [NormedAddCommGroup W] [SecondCountableTopology W]
    (h : T → C(K, W)) (hm : ∀ x, AEStronglyMeasurable (fun t => h t x) μ) : AEStronglyMeasurable h μ := by sorry
