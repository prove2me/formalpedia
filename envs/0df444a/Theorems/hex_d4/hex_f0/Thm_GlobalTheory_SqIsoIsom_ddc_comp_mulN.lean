-- Prove2me | Theorems.hex_d4.hex_f0.Thm_GlobalTheory_SqIsoIsom_ddc_comp_mulN
-- name    : GlobalTheory.SqIsoIsom.ddc_comp_mulN
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:31:13.973398+00:00
-- url     : https://prove2.me/theorems/d4f0edac-2470-5ec1-ad76-b947cf5c9860
-- title:
--   Sq Iso Isom: ddc comp mul N
-- statement:
--   The Sq Iso Isom construction uses the ddc comp mul N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SquareIsoIsometryCubical.lean#L100-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SquareIsoIsometryCubical.lean#L100-L107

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

theorem GlobalTheory.SqIsoIsom.ddc_comp_mulN {s : Set (Pt E g)} {u : Pt E g → ℝ} (n : ℤ) (hs : IsOpen s)
    (hmap : Set.MapsTo (mulN n) s s) (hu : ContDiffOn ℝ 2 u s) :
    ∀ P ∈ s, ∀ v w : Pt E g, ddc (fun Q => u (mulN n Q)) P v w =
      ddc u (mulN n P) (mulN n v) (mulN n w) := by sorry
