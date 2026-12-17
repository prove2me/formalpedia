-- Prove2me | Theorems.hex_4a.hex_01.Thm_GlobalTheory_T_kaehlerOneForm_eq_zero_of_uniformised_values
-- name    : GlobalTheory.T.kaehlerOneForm_eq_zero_of_uniformised_values
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:56:31.288364+00:00
-- url     : https://prove2.me/theorems/4a0120f7-41bb-55d4-ba62-62fbe1c0f900
-- title:
--   T: kaehler One Form eq zero of uniformised values
-- statement:
--   The T construction uses the kaehler One Form eq zero of uniformised values property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KaehlerOneFormEqZeroOfUniformisedValuesStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KaehlerOneFormEqZeroOfUniformisedValuesStatement.lean#L8-L9

import Mathlib
import Definitions.hex_f5.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KaehlerOneFormEqZeroOfUniformisedValues
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
import Definitions.hex_ec.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KaehlerOneFormEqZeroOfUniformisedValuesStatement
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR GlobalTheory.CechPer
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.kaehlerOneForm_eq_zero_of_uniformised_values : ∀ (A : Over (Sp ℂ)) [GrpObj A] (g : ℕ) (L : LB A.left) (u : HolUnif A L g), IsAbelianScheme A → ∀ (U : A.left.affineOpens) (ξ : Ω[Sec (str A) U.1⁄ℂ]), (∀ z ∈ pre u.ex U.1, evForm u.ex U.1 z ξ = 0) → ξ = 0 := by sorry
