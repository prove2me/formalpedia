-- Prove2me | Theorems.hex_6a.hex_f2.Thm_GlobalTheory_T_semipositive_nonneg_combination
-- name    : GlobalTheory.T.semipositive_nonneg_combination
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T20:35:55.909488+00:00
-- url     : https://prove2.me/theorems/6af2e1b0-13f7-521c-86ab-425c0cfd21af
-- title:
--   T: semipositive nonneg combination
-- statement:
--   The T construction uses the semipositive nonneg combination property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemipositiveNonnegCombinationStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemipositiveNonnegCombinationStatement.lean#L8-L9

import Mathlib
import Definitions.hex_b5.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemipositiveNonnegCombination
import Mathlib
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_b1.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemipositiveNonnegCombinationStatement
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.semipositive_nonneg_combination : ∀ {k : Type} [CommRing k] {X : Scheme.{0}} {p : X ⟶ Sp k} (ι : Type) [Fintype ι] (L : ι → GlobalTheory.HermLB p) (n : ι → ℤ) (D : ℕ), (∀ i, (L i).SemiPos D) → (∀ i, 0 ≤ n i) → (GlobalTheory.ArInt.comb L n).SemiPos D := by sorry
