-- Prove2me | Theorems.hex_7c.hex_a2.Thm_GlobalTheory_T_whittakerBumpArchimedeanFactor_contDiffOn_invertible
-- name    : GlobalTheory.T.whittakerBumpArchimedeanFactor_contDiffOn_invertible
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:59:58.578661+00:00
-- url     : https://prove2.me/theorems/7ca2dcd6-737b-5506-829f-c3b1ec45ed03
-- title:
--   T: whittaker Bump Archimedean Factor cont Diff On invertible
-- statement:
--   The T construction uses the whittaker Bump Archimedean Factor cont Diff On invertible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WhittakerBumpArchimedeanFactorContDiffOnInvertibStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WhittakerBumpArchimedeanFactorContDiffOnInvertibStatement.lean#L7-L8

import Mathlib
import Definitions.hex_d5.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhittakerBumpArchimedeanFactorContDiffOnInvertib
import Definitions.hex_ee.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperDiagEqSdM
import Definitions.hex_5e.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhittakerBumpArchimedeanFactorContDiffOnInvertibStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep Matrix MeasureTheory GlobalTheory.WhitBump
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.whittakerBumpArchimedeanFactor_contDiffOn_invertible : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (n : ℕ) (f : Lie E n → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ invSet E n → ContDiffOn ℝ ∞ (bumpInf f) (invSet E n) := by sorry
