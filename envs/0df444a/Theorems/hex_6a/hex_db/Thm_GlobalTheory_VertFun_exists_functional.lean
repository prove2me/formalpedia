-- Prove2me | Theorems.hex_6a.hex_db.Thm_GlobalTheory_VertFun_exists_functional
-- name    : GlobalTheory.VertFun.exists_functional
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:18:35.26966+00:00
-- url     : https://prove2.me/theorems/6adb5e63-49f2-576a-954d-1aac4b31fdfa
-- title:
--   Vert Fun: exists functional
-- statement:
--   The Vert Fun construction uses the exists functional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticHeightPolynomialInDegrees.lean#L41-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticHeightPolynomialInDegrees.lean#L41-L49

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_d4.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfSwap2
import Definitions.hex_3d.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapSumSwap
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_a7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemConeOfMem
import Definitions.hex_0c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsOfInduces
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsLinearMapMultilinearMapBaseChange
import Definitions.hex_ca.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleSectionsAvoidClosedPoints
import Definitions.hex_39.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedSubschemeModLProjective
import Definitions.hex_60.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticHeightPolynomialInDegrees
import Theorems.hex_b7.hex_2d.Thm_GlobalTheory_ArtinKernel_exists_functional
import Theorems.hex_05.hex_23.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_lin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open GlobalTheory.Cartier GlobalTheory.CovTest.SwapLine
open scoped Classical
open GlobalTheory GlobalTheory.VertFun

theorem GlobalTheory.VertFun.exists_functional {ι : Type} [Fintype ι] (e : ℕ) (I : (Fin e → ι) → ℝ) :
    ∃ T : MvPolynomial ι ℝ →ₗ[ℝ] ℝ, ∀ x : ι → ℝ, T (lin x ^ e) = ∑ a : Fin e → ι, (∏ j, x (a j)) * I a := by sorry
