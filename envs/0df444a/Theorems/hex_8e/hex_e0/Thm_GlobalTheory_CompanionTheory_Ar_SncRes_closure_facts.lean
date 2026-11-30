-- Prove2me | Theorems.hex_8e.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_SncRes_closure_facts
-- name    : GlobalTheory.CompanionTheory.Ar.SncRes.closure_facts
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:06:28.34272+00:00
-- url     : https://prove2.me/theorems/8ee0e1a7-8f46-5a77-983c-f0179788da7e
-- title:
--   Snc Res: closure facts
-- statement:
--   The Snc Res construction uses the closure facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AdjoinCoordsArithVar.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AdjoinCoordsArithVar.lean#L30-L32

import Mathlib
import Definitions.hex_b9.hex_12.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSncModel
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_2b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ValRPullbackTwistingSheafTransition
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_b8.hex_05.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ZarhinBundleKernelFirstCoordEquations
import Definitions.hex_45.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncChartPoint
import Definitions.hex_ad.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProjectivePointImageReducedStatement
import Definitions.hex_50.hex_38.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StandardSmoothBasicOpenStatement
import Definitions.hex_43.hex_28.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LiftGenericPointOverIsoOpenStatement
import Definitions.hex_e7.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProjectivePointCoordsExistStatement
import Definitions.hex_85.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularValuesInAdjoinedFieldStatement
import Definitions.hex_1a.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SegreProductAffineChartStatement
import Definitions.hex_ce.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncChartOfSmoothCoordsStatement
import Definitions.hex_a7.hex_de.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsStandardSmoothLocalizationStatement
import Definitions.hex_9d.hex_55.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StandardSmoothChartOfNonzeroStatement
import Definitions.hex_56.hex_88.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HomogeneousFormNonvanishingPointStatement
import Definitions.hex_02.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AdjoinCoordsArithVar
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace valR)
open ReciprocityTheory.ChartRestriction.G.Geo.ResK
open GlobalTheory.ProjSpace GlobalTheory.Points GlobalTheory.TuplePoint
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncRes
variable {Ω : Type} [Field Ω] [CharZero Ω]

theorem GlobalTheory.CompanionTheory.Ar.SncRes.closure_facts {N : ℕ} (x : Fin (N + 1) → Ω) (hx : x ≠ 0) :
    IsReduced (point ℚ x hx).image ∧ IsDominant (point ℚ x hx).toImage := by sorry
