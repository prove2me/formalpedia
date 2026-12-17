-- Prove2me | Theorems.hex_d7.hex_cc.Thm_GlobalTheory_ScalarCuspTwist_exists_scalar_cusp_indefinite
-- name    : GlobalTheory.ScalarCuspTwist.exists_scalar_cusp_indefinite
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:45:08.025484+00:00
-- url     : https://prove2.me/theorems/d7cc5db3-a23f-57c0-9ef8-1b656ddbf856
-- title:
--   Scalar Cusp Twist: exists scalar cusp indefinite
-- statement:
--   The Scalar Cusp Twist construction uses the exists scalar cusp indefinite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsScalarCuspFormIndefiniteUnitaryShimura.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsScalarCuspFormIndefiniteUnitaryShimura.lean#L11-L13

import Mathlib
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_8d.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsScalarOfModels
import Definitions.hex_a4.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroCuspSectionLargeEvenScalarWeightStatement
import Definitions.hex_b1.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsScalarCuspFormIndefiniteUnitaryShimura
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore
open GlobalTheory GlobalTheory.ScalarCuspTwist

theorem GlobalTheory.ScalarCuspTwist.exists_scalar_cusp_indefinite : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (r : ℕ) (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r) (x : ℝ), Laws U x → 1 ≤ Dw.p → 1 ≤ Dw.q → ¬ (∃ m : ℕ, 1 ≤ m ∧ m ^ 4 ≤ ReciprocityTheory.ChartRestriction.G.I2.PT.f E ∧ (ReciprocityTheory.ChartRestriction.G.I2.PT.f E : ℝ) ^ 2 ≤ ReciprocityTheory.ChartRestriction.G.I2.PT.rd E ∧ 16 ≤ ReciprocityTheory.ChartRestriction.G.I2.PT.rd E ∧ (Dw.p ≤ m ∨ Dw.q ≤ m)) → ∀ (σ : c.F →+* ℂ), GoodEmb c σ → ∀ (Z : Comp Xo c), ∃ n₀ : ℕ, 0 < n₀ ∧ Even n₀ ∧ ∃ f₀ ∈ cusp Xo c U 0 n₀, ∃ z ∈ framesOn (U σ) Z, rdU (U σ) f₀ z.1 z.2 ≠ 0 := by sorry
