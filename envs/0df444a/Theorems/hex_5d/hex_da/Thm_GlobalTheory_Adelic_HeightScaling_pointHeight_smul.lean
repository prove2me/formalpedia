-- Prove2me | Theorems.hex_5d.hex_da.Thm_GlobalTheory_Adelic_HeightScaling_pointHeight_smul
-- name    : GlobalTheory.Adelic.HeightScaling.pointHeight_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:10:46.996698+00:00
-- url     : https://prove2.me/theorems/5dda4e18-9e2a-5992-8cb1-82580ebbfb45
-- title:
--   Height Scaling: point Height smul
-- statement:
--   The Height Scaling construction uses the point Height smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalizedPointHeightLatticeSmul.lean#L68-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalizedPointHeightLatticeSmul.lean#L68-L83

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

theorem GlobalTheory.Adelic.HeightScaling.pointHeight_smul : ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] (N n : ℕ) (w : Matrix (Fin N) (Fin n) F) (A : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ), Submodule.span F (Set.range w.col) = ⊤ → (∀ σ, (A σ).det ≠ 0) → ∀ (y : Fin N → K) (c : K), y ≠ 0 → c ≠ 0 → pointHeight w A (c • y) = pointHeight w A y := by sorry
