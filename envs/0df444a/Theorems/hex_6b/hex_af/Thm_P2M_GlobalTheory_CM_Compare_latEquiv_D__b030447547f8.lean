-- Prove2me | Theorems.hex_6b.hex_af.Thm_P2M_GlobalTheory_CM_Compare_latEquiv_D__b030447547f8
-- name    : P2M_GlobalTheory_CM_Compare_latEquiv_D__b030447547f8
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T05:50:30.225596+00:00
-- url     : https://prove2.me/theorems/6bafff4b-155b-5d23-9b0b-a3ce181fb60d
-- title:
--   P2 M Global Theory CM Compare lat Equiv D  b030447547f8: P2 M Global Theory CM Compare lat Equiv D  b030447547f8
-- statement:
--   The P2 M Global Theory CM Compare lat Equiv D  b030447547f8 construction uses the P2 M Global Theory CM Compare lat Equiv D  b030447547f8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsKroneckerCharIff.lean#L198-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsKroneckerCharIff.lean#L198-L198

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_f9.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_LinePeriodExponential
import Definitions.hex_7d.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveLieCharacterOfAdjoinGenerator
import Definitions.hex_36.hex_06.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPosKeyArchAt
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_4a.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsKroneckerCharIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.Compare
open GlobalTheory.IndefiniteRowSideFullHecke
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {g : ℕ} {ty : Fin g → (E →+* ℂ)} {Pe : D.La →+ (Fin g → ℂ)} (hP : IsPeriod D ty Pe)

theorem P2M_GlobalTheory_CM_Compare_latEquiv_D__b030447547f8 {Λ : ℝ} (X : LogarithmicDifferentialCharacter.LatData hP Λ) : (latEquiv hP Λ X).1.D₁ = X.A := by sorry

alias «GlobalTheory».«CM».«Compare».«latEquiv_D₁» := P2M_GlobalTheory_CM_Compare_latEquiv_D__b030447547f8
