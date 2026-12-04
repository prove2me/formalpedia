-- Prove2me | Theorems.hex_b2.hex_f7.Thm_GlobalTheory_CompanionTheory_Ar_Flat_BdryModel_isRiem_frame
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.BdryModel.isRiem_frame
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:05:32.538037+00:00
-- url     : https://prove2.me/theorems/b2f75a44-67c9-53c9-801a-09e17aafdb38
-- title:
--   Bdry Model: is Riem frame
-- statement:
--   The Bdry Model construction uses the is Riem frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/LieModelOfIsLieBasis.lean#L208-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/LieModelOfIsLieBasis.lean#L208-L215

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
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi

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

theorem GlobalTheory.CompanionTheory.Ar.Flat.BdryModel.isRiem_frame {z : Fin n → ℂ} {Hm : Matrix (Fin C.g) (Fin C.g) ℂ} (h : C.IsRiem z Hm)
    (v : Fin C.g → (epsAt (spMap (C.ψ z)) ⟶ C.t.G)) (hv : C.IsVal z (fun i => Pi.single i 1) v)
    (Γ : Matrix (Fin C.g) (Fin C.g) ℂ) :
    IsHodgeGram C.t.G C.t.PP.L (spMap (C.ψ z)) v Γ ↔ ∀ i j, Γ i j = Real.pi * Hm i j := by sorry
