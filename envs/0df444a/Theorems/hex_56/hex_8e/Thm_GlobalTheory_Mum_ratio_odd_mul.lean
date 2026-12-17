-- Prove2me | Theorems.hex_56.hex_8e.Thm_GlobalTheory_Mum_ratio_odd_mul
-- name    : GlobalTheory.Mum.ratio_odd_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:04:42.775361+00:00
-- url     : https://prove2.me/theorems/568efc1b-b687-56df-8b0c-ed9cf6f559dd
-- title:
--   Mum: ratio odd mul
-- statement:
--   The Mum construction uses the ratio odd mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaExpansionScalarsRatioOddMul.lean#L19-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaExpansionScalarsRatioOddMul.lean#L19-L49

import Mathlib
import Definitions.hex_31.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLeadOfUnif
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_e0.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOddMultiplicationPullbackThetaFamilyDegreeStatement
import Definitions.hex_16.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpansionScalarArbitraryOfMembersZeroStatement
import Definitions.hex_b0.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpansionSecondScalarDeterminedOfNonzeroStatement
import Definitions.hex_24.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverTraitExpansionScaleBothScalarsStatement
import Definitions.hex_32.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRatioOfExpansionsProportionalAtTraitStatement
import Definitions.hex_73.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaExpansionScalarsRatioOddMul
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.Mum

theorem GlobalTheory.Mum.ratio_odd_mul : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], Base R → ∀ (D : DegData R (maximalIdeal R)) (C : LabCover D) (m : ℕ), Odd m → ∀ Φ : IntFam (maximalIdeal R) D.toPre (m ^ 2) → SecK C.P.L.L C.α (m ^ 2), (∀ (W : Type) [CommRing W] [IsDomain W] [IsLocalRing W] (T : Trait C W), ∃ u : Wˣ, ∀ F, T.Exp 1 u (Φ F) F) → ∀ (F₁ : IntFam (maximalIdeal R) D.toPre 1) (θ₀ : SecK C.P.L.L C.α 1), (∀ (W : Type) [CommRing W] [IsDomain W] [IsLocalRing W] (T : Trait C W), ∃ a b : W, a ≠ 0 ∧ b ≠ 0 ∧ T.Exp a b θ₀ F₁) → ∃ r t : R, r ≠ 0 ∧ t ≠ 0 ∧ ∀ (W : Type) [CommRing W] [IsDomain W] [IsLocalRing W] (T : Trait C W), ∃ (a b : W) (v : Wˣ), a ≠ 0 ∧ b ≠ 0 ∧ T.Exp a b θ₀ F₁ ∧ b * T.φ t = a * T.φ r * v := by sorry
