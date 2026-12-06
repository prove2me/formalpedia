-- Prove2me | Theorems.hex_96.hex_61.Thm_GlobalTheory_FlagZ_WeightDrop_coef_eq_zero
-- name    : GlobalTheory.FlagZ.WeightDrop.coef_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:45:37.353646+00:00
-- url     : https://prove2.me/theorems/966112eb-98e0-5023-a4c1-846be43d5482
-- title:
--   Weight Drop: coef eq zero
-- statement:
--   The Weight Drop construction uses the coef eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsometricPullDetDual.lean#L79-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsometricPullDetDual.lean#L79-L85

import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_1d.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ResidueDegreeOfIsClosedImmersion_506cfde0f956a738
import Definitions.hex_6d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialFlagSmoothArithmetic
import Definitions.hex_3e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellVarietyDimensionCounts
import Definitions.hex_36.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometricPullDetDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.FlagZ GlobalTheory.ArInt Formalism.DegreeFormula GlobalTheory.HermLB
open GlobalTheory GlobalTheory.FlagZ GlobalTheory.FlagZ.WeightDrop
variable {ι : Type} [Fintype ι] {N : ℕ}

theorem GlobalTheory.FlagZ.WeightDrop.coef_eq_zero (lam : ι → Fin N → ℤ) (τ : ι) (j : ℕ) (h₁ : 1 ≤ j) (h₂ : j < N)
    (h : ∀ a b : Fin N, (b : ℕ) = a + 1 → (b : ℕ) = j → lam τ a = lam τ b) :
    coef lam (τ, ⟨j, by omega⟩) = 0 := by sorry
