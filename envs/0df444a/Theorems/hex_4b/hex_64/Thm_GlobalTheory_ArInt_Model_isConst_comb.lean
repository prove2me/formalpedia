-- Prove2me | Theorems.hex_4b.hex_64.Thm_GlobalTheory_ArInt_Model_isConst_comb
-- name    : GlobalTheory.ArInt.Model.isConst_comb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T08:51:52.414121+00:00
-- url     : https://prove2.me/theorems/4b640533-c7e2-51df-a092-ff6c84df6f7b
-- title:
--   Model: is Const comb
-- statement:
--   The Model construction uses the is Const comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/GenericPointAsIdeal.lean#L40-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/GenericPointAsIdeal.lean#L40-L45

import Mathlib
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_f5.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenericPointAsIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArithBase GlobalTheory.CechPic
open GlobalTheory GlobalTheory.ArInt GlobalTheory.ArInt.Model
variable {L M : HermLB (𝟙 (Sp ℤ))} {s t : ℝ}

theorem GlobalTheory.ArInt.Model.isConst_comb {ι : Type} [Fintype ι] {L : ι → HermLB (𝟙 (Sp ℤ))} {t : ι → ℝ} (h : ∀ i, IsConst (L i) (t i))
    (n : ι → ℤ) : IsConst (comb L n) (∑ i, n i * t i) := by sorry
