-- Prove2me | Theorems.hex_76.hex_a2.Thm_GlobalTheory_ExpUnifAH_exists_unif_isFactorAH_of_isExp
-- name    : GlobalTheory.ExpUnifAH.exists_unif_isFactorAH_of_isExp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:07:06.29522+00:00
-- url     : https://prove2.me/theorems/76a2ff09-6413-59ea-ae58-24e84ff54151
-- title:
--   Exp Unif AH: exists unif is Factor AH of is Exp
-- statement:
--   The Exp Unif AH construction uses the exists unif is Factor AH of is Exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAppellHumbertFrameOfComplexExponential.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAppellHumbertFrameOfComplexExponential.lean#L11-L13

import Mathlib
import Definitions.hex_73.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Uniformised
import Definitions.hex_5f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAHOfIsFactorAH
import Definitions.hex_d3.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAppellHumbertFrameOfExponential
import Definitions.hex_e6.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAppellHumbertFrameOfComplexExponential
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
open GlobalTheory GlobalTheory.ExpUnifAH

theorem GlobalTheory.ExpUnifAH.exists_unif_isFactorAH_of_isExp : ∀ (A : Over (Sp ℂ)) [GrpObj A] [IsCommMonObj A] (g : ℕ), IsAbelianScheme A → SmoothOfRelativeDimension g A.hom → ∀ (M : LB A.left), M.IsLB → ∀ (e : (Fin g → ℂ) → (Over.mk (𝟙 (Sp ℂ)) ⟶ A)), IsExp (𝟙 (Sp ℂ)) e → ∃ (u : HolUnif A M g) (Hm : Matrix (Fin g) (Fin g) ℂ) (χ : u.Λ → ℂ), (∀ z, u.ex z = e z) ∧ GlobalTheory.TorusRM.IsFactorAH u Hm χ := by sorry
