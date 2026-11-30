-- Prove2me | Theorems.hex_d9.hex_4a.Thm_GlobalTheory_MaxCusp_fz_of_not
-- name    : GlobalTheory.MaxCusp.fz_of_not
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:45:11.315644+00:00
-- url     : https://prove2.me/theorems/d94a1346-7913-532f-b96b-95fd9a58f659
-- title:
--   Max Cusp: fz of not
-- statement:
--   The Max Cusp construction uses the fz of not property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsIsMaximalMemSpan.lean#L184-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsIsMaximalMemSpan.lean#L184-L186

import Mathlib
import Definitions.hex_04.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsLZBasis
import Definitions.hex_e8.hex_03.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HyperbolicFlagDataBasePoint
import Definitions.hex_b0.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IntegerRingSmulMemSubmodule
import Definitions.hex_d2.hex_72.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsMaximalMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MaxCusp
open NumberField Complex MeasureTheory Module ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.TorusFourier
open scoped ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r d : ℕ}
variable (X : Data E r)

theorem GlobalTheory.MaxCusp.fz_of_not {g : ℕ} {χ : X.Ψ → Fin d → Fin d → ℂ} (h : ¬ (IsHerm χ ∧ IsFreqZ X g χ))
    (u : Fin d → Fin r → E) (G : Frame X.Ψ r → ℂ) (x : Frame X.Ψ r) : fz X u g χ G x = 0 := by sorry
