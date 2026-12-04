-- Prove2me | Theorems.hex_a3.hex_8e.Thm_GlobalTheory_ScalarPoin_phla_laS_cpt
-- name    : GlobalTheory.ScalarPoin.phla_laS_cpt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T08:23:34.4067+00:00
-- url     : https://prove2.me/theorems/a38e0de7-d2d6-5a95-9b26-cc39dcb101f6
-- title:
--   Scalar Poin: phla la S cpt
-- statement:
--   The Scalar Poin construction uses the phla la S cpt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MetricScalarPoincareWeightEqTwoMulPotential.lean#L9-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MetricScalarPoincareWeightEqTwoMulPotential.lean#L9-L44

import Mathlib
import Definitions.hex_e3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QSPow
import Definitions.hex_7a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_PhlaBlockWtCpt
import Definitions.hex_cd.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricScalarPoincareWeightEqTwoMulPotential
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst GlobalTheory.ScalarPoin MeasureTheory
open GlobalTheory GlobalTheory.ScalarPoin

theorem GlobalTheory.ScalarPoin.phla_laS_cpt : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r)
    (x0 : Frame X.Ψ r), IsOrth X x0 → ∀ (k : ℕ) (z : ReciprocityTheory.L2DbarEstimates.V (nd X)), z ∈ OmF X x0 →
    phla X (laS X k) (cpt X x0 z) = 2 * (k : ℝ) * rhF X x0 z := by sorry
