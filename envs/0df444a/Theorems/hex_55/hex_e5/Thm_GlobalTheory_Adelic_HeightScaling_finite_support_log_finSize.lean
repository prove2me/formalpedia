-- Prove2me | Theorems.hex_55.hex_e5.Thm_GlobalTheory_Adelic_HeightScaling_finite_support_log_finSize
-- name    : GlobalTheory.Adelic.HeightScaling.finite_support_log_finSize
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:10:42.09701+00:00
-- url     : https://prove2.me/theorems/55e5704a-a85e-5401-bd58-3cf7714d47db
-- title:
--   Height Scaling: finite support log fin Size
-- statement:
--   The Height Scaling construction uses the finite support log fin Size property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalizedPointHeightLatticeSmul.lean#L43-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalizedPointHeightLatticeSmul.lean#L43-L66

import Mathlib
import Definitions.hex_dd.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeightIffOfDegreeEq
import Definitions.hex_99.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalizedPointHeightLatticeSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField GlobalTheory.ChowHt GlobalTheory.Adelic
open GlobalTheory GlobalTheory.Adelic GlobalTheory.Adelic.HeightScaling
variable {F K : Type} [Field F] [Field K] [NumberField K] {N n : ℕ}

theorem GlobalTheory.Adelic.HeightScaling.finite_support_log_finSize {w : Matrix (Fin N) (Fin n) F} (hw : Submodule.span F (Set.range w.col) = ⊤)
    (φ : F →+* K) {y : Fin N → K} (hy : y ≠ 0) :
    (Function.support fun v : FinitePlace K => Real.log (finSize w φ v.1 y)).Finite := by sorry
