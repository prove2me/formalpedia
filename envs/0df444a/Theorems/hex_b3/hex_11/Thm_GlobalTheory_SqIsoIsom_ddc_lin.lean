-- Prove2me | Theorems.hex_b3.hex_11.Thm_GlobalTheory_SqIsoIsom_ddc_lin
-- name    : GlobalTheory.SqIsoIsom.ddc_lin
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:32:41.689814+00:00
-- url     : https://prove2.me/theorems/b311a3b1-2399-4089-9ee0-c4df3dada1c4
-- title:
--   Sq Iso Isom: ddc lin
-- statement:
--   The Sq Iso Isom construction uses the ddc lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SquareIsoIsometryCubical.lean#L51-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SquareIsoIsometryCubical.lean#L51-L75

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_cb.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricDeterminedByCurvatureZeroSectionStatement
import Definitions.hex_d1.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormMulPullZeroSectionStatement
import Definitions.hex_b8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicSmoothOnOpenStatement
import Definitions.hex_0f.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormSqHolomorphicPluriharmonicStatement
import Definitions.hex_54.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareIsoIsometryCubical
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SqIsoIsom
variable {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem GlobalTheory.SqIsoIsom.ddc_lin {s : Set (Pt E g)} {u u₁ u₂ : Pt E g → ℝ} (c : ℝ) (hs : IsOpen s)
    (h1 : ContDiffOn ℝ 2 u₁ s) (h2 : ContDiffOn ℝ 2 u₂ s) (he : ∀ Q ∈ s, u Q = c * u₁ Q + u₂ Q) :
    ∀ P ∈ s, ∀ v w : Pt E g, ddc u P v w = c * ddc u₁ P v w + ddc u₂ P v w := by sorry
