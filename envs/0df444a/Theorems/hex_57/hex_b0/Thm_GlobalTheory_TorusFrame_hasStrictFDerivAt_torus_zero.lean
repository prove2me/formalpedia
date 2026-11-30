-- Prove2me | Theorems.hex_57.hex_b0.Thm_GlobalTheory_TorusFrame_hasStrictFDerivAt_torus_zero
-- name    : GlobalTheory.TorusFrame.hasStrictFDerivAt_torus_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:47:23.063517+00:00
-- url     : https://prove2.me/theorems/57b08ab6-330a-597d-aac0-ee8836daaaac
-- title:
--   Torus Frame: has Strict FDeriv At torus zero
-- statement:
--   The Torus Frame construction uses the has Strict FDeriv At torus zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasStrictFDerivAtDiagonalTorusZero.lean#L8-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasStrictFDerivAtDiagonalTorusZero.lean#L8-L31

import Mathlib
import Definitions.hex_94.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetOfIsOrth
import Definitions.hex_26.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasStrictFDerivAtDiagonalTorusZero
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

theorem GlobalTheory.TorusFrame.hasStrictFDerivAt_torus_zero (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (Ψ : Finset (E →+* ℂ)) (x : Frame Ψ r) : HasStrictFDerivAt (fun θ : Ψ → Fin (r - 1) → ℝ => fun τ a b => (mat x τ * diagonal (fun c => Complex.exp (Complex.I * (angles (θ τ) c : ℂ))) * (mat x τ)⁻¹) a b) (torusDer x) 0 := by sorry
