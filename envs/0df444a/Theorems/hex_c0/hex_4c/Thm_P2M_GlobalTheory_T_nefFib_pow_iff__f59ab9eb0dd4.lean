-- Prove2me | Theorems.hex_c0.hex_4c.Thm_P2M_GlobalTheory_T_nefFib_pow_iff__f59ab9eb0dd4
-- name    : P2M_GlobalTheory_T_nefFib_pow_iff__f59ab9eb0dd4
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T20:14:33.363614+00:00
-- url     : https://prove2.me/theorems/c04c92cf-ed3d-57f0-b890-a0408f1b1b4d
-- title:
--   P2 M Global Theory T nef Fib pow iff  f59ab9eb0dd4: P2 M Global Theory T nef Fib pow iff  f59ab9eb0dd4
-- statement:
--   The P2 M Global Theory T nef Fib pow iff  f59ab9eb0dd4 construction uses the P2 M Global Theory T nef Fib pow iff  f59ab9eb0dd4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NefFibPowIffStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NefFibPowIffStatement.lean#L6-L7

import Mathlib
import Definitions.hex_9e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibPowIff
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_b5.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibPowIffStatement
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.CechPic
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_nefFib_pow_iff__f59ab9eb0dd4 : ∀ (k : Type) [CommRing k] [Module.Finite ℤ k] (X : Scheme.{0}) (p : X ⟶ Sp k), IsProjOver p → ∀ (L : HermLB p) (m : ℕ), 0 < m → (ArInt.NefFib (L.pow m) ↔ ArInt.NefFib L) := by sorry

alias «GlobalTheory».«T».«nefFib_pow_iff'» := P2M_GlobalTheory_T_nefFib_pow_iff__f59ab9eb0dd4
