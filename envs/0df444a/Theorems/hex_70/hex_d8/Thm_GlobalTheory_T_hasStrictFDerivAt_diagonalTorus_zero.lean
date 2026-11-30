-- Prove2me | Theorems.hex_70.hex_d8.Thm_GlobalTheory_T_hasStrictFDerivAt_diagonalTorus_zero
-- name    : GlobalTheory.T.hasStrictFDerivAt_diagonalTorus_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:27:24.866254+00:00
-- url     : https://prove2.me/theorems/70d869e3-f4c2-4391-9dd5-1f2d03e7382c
-- title:
--   T: has Strict FDeriv At diagonal Torus zero
-- statement:
--   The T construction uses the has Strict FDeriv At diagonal Torus zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasStrictFDerivAtDiagonalTorusZeroStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasStrictFDerivAtDiagonalTorusZeroStatement.lean#L8-L9

import Mathlib
import Definitions.hex_26.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasStrictFDerivAtDiagonalTorusZero
import Mathlib
import Definitions.hex_94.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetOfIsOrth
import Definitions.hex_d7.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasStrictFDerivAtDiagonalTorusZeroStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hasStrictFDerivAt_diagonalTorus_zero : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (Ψ : Finset (E →+* ℂ)) (x : Frame Ψ r), HasStrictFDerivAt (fun θ : Ψ → Fin (r - 1) → ℝ => fun τ a b => (mat x τ * diagonal (fun c => Complex.exp (Complex.I * (angles (θ τ) c : ℂ))) * (mat x τ)⁻¹) a b) (torusDer x) 0 := by sorry
