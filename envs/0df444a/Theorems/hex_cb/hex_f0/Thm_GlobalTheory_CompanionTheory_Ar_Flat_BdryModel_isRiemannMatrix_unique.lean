-- Prove2me | Theorems.hex_cb.hex_f0.Thm_GlobalTheory_CompanionTheory_Ar_Flat_BdryModel_isRiemannMatrix_unique
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.BdryModel.isRiemannMatrix_unique
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:18:58.358422+00:00
-- url     : https://prove2.me/theorems/cbf08610-ff59-55eb-9948-14efb9d1fc38
-- title:
--   Bdry Model: is Riemann Matrix unique
-- statement:
--   The Bdry Model construction uses the is Riemann Matrix unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/LieModelOfIsLieBasis.lean#L217-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/LieModelOfIsLieBasis.lean#L217-L223

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_d0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsAffineLieBasisBaseChange
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_25.hex_a2.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_NotIsProjOverAffineLine
import Definitions.hex_96.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCRing
import Definitions.hex_c8.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniversalFibreUniformisedTriple
import Definitions.hex_9f.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsModuliNonemptyPositiveDimStatement
import Definitions.hex_82.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieModelOfIsLieBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.BdryModel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
variable {Xo : Moduli D l} {σ : KA l →+* ℂ} {n a : ℕ} (C : BdryChart Xo σ n a)

theorem GlobalTheory.CompanionTheory.Ar.Flat.BdryModel.isRiemannMatrix_unique {z : Fin n → ℂ} {H₁ H₂ : Matrix (Fin C.g) (Fin C.g) ℂ} (h₁ : C.IsRiem z H₁)
    (h₂ : C.IsRiem z H₂) : H₁ = H₂ := by sorry
