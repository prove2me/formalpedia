-- Prove2me | Theorems.hex_b3.hex_27.Thm_GlobalTheory_TorusFrame_torusDer_skew_diag
-- name    : GlobalTheory.TorusFrame.torusDer_skew_diag
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:47:54.413797+00:00
-- url     : https://prove2.me/theorems/b327b4de-8cd5-437b-8062-77aba5182e11
-- title:
--   Torus Frame: torus Der skew diag
-- statement:
--   The Torus Frame construction uses the torus Der skew diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusTangentMemSpecialUnitaryLieDiagonal.lean#L78-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusTangentMemSpecialUnitaryLieDiagonal.lean#L78-L81

import Mathlib
import Definitions.hex_94.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetOfIsOrth
import Definitions.hex_f9.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusTangentMemSpecialUnitaryLieDiagonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Filter Topology GlobalTheory.SUVol GlobalTheory.RiemConst ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates GlobalTheory.TorusFrame
open scoped ENNReal
open GlobalTheory GlobalTheory.TorusFrame
open Complex
open scoped ComplexConjugate

theorem GlobalTheory.TorusFrame.torusDer_skew_diag {r : ℕ} (G M : Matrix (Fin r) (Fin r) ℂ) (hu : IsUnit M.det) (d s : Fin r → ℂ)
    (hd : ∀ a, conj (d a) = -d a) (hJ : Mᵀ * G * M.map (starRingEnd ℂ) = diagonal s) :
    (M * diagonal d * M⁻¹)ᵀ * G + G * (M * diagonal d * M⁻¹).map (starRingEnd ℂ) = 0 := by sorry
