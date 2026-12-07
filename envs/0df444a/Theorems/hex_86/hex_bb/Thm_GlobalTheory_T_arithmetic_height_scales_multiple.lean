-- Prove2me | Theorems.hex_86.hex_bb.Thm_GlobalTheory_T_arithmetic_height_scales_multiple
-- name    : GlobalTheory.T.arithmetic_height_scales_multiple
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:01:44.000927+00:00
-- url     : https://prove2.me/theorems/86bb5cd5-de68-5e6f-8ffc-0ac67e8575ed
-- title:
--   T: arithmetic height scales multiple
-- statement:
--   The T construction uses the arithmetic height scales multiple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticHeightScalesMultipleStatement.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticHeightScalesMultipleStatement.lean#L9-L13

import Mathlib
import Definitions.hex_04.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticHeightScalesMultiple
import Mathlib
import Definitions.hex_1d.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ResidueDegreeOfIsClosedImmersion_506cfde0f956a738
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_fc.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticHeightScalesMultipleStatement
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.HermLB GlobalTheory.ArInt
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.arithmetic_height_scales_multiple : GlobalTheory.Published.CycleHeights → ∀ (k : Type) [CommRing k] (X : Scheme.{0}) (p : X ⟶ Sp k) (D : ℕ), IsArithVar p D →
    ∀ (ι : Type) [Fintype ι] (L : ι → HermLB p) (n : ι → ℤ) (m : ℕ) (h h' : X → ℝ),
    (comb L n).IsArithHeight h → (comb L (fun i => (m : ℤ) * n i)).IsArithHeight h' →
    ∀ x : X, ArInt.IsAlgPt x → h' x = m * h x := by sorry
