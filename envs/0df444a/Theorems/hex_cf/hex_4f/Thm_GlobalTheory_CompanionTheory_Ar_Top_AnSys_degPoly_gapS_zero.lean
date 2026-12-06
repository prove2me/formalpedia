-- Prove2me | Theorems.hex_cf.hex_4f.Thm_GlobalTheory_CompanionTheory_Ar_Top_AnSys_degPoly_gapS_zero
-- name    : GlobalTheory.CompanionTheory.Ar.Top.AnSys_degPoly_gapS_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:44:23.967271+00:00
-- url     : https://prove2.me/theorems/cf4ff2da-230f-52d6-bb65-7cf33ef2a6bf
-- title:
--   Top: An Sys deg Poly gap S zero
-- statement:
--   The Top construction uses the An Sys deg Poly gap S zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/EvalRhoAntisymDeltaNe.lean#L73-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/EvalRhoAntisymDeltaNe.lean#L73-L75

import Mathlib
import Definitions.hex_59.hex_f7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_AgreementPos
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_e9.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_KillNoneFormPoly
import Definitions.hex_a7.hex_86.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagVarietyBoundaryDimensionDropStatement
import Definitions.hex_88.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ProportionalStatement
import Definitions.hex_e3.hex_46.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerArithAgreementStatement
import Definitions.hex_67.hex_38.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerGeometricAgreementStatement
import Definitions.hex_4a.hex_08.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagDegreePolynomialEvalStatement
import Definitions.hex_da.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagHeightPolynomialEvalStatement
import Definitions.hex_54.hex_70.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_EvalRhoAntisymDeltaNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top

theorem GlobalTheory.CompanionTheory.Ar.Top.AnSys_degPoly_gapS_zero {D : ℕ} {σ : Type} [Fintype σ] (S : PB.AnSys D (Option σ)) (c : σ → ℝ) :
    eval (fun o : Option σ => o.elim 0 c) S.degPoly = eval c (S.comap some).degPoly := by sorry
