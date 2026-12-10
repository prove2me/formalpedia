-- Prove2me | Theorems.hex_8c.hex_3d.Thm_GlobalTheory_CompanionTheory_Ar_QuotLoc_exists_pull_form
-- name    : GlobalTheory.CompanionTheory.Ar.QuotLoc.exists_pull_form
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T08:26:26.654896+00:00
-- url     : https://prove2.me/theorems/8c3d2c1f-d0c3-5739-b1e3-a11067ebf5d7
-- title:
--   Quot Loc: exists pull form
-- statement:
--   The Quot Loc construction uses the exists pull form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PrincipalNearBoundary.lean#L31-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PrincipalNearBoundary.lean#L31-L49

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_55.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsAbLift
import Definitions.hex_2e.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogPeriodLimitStatement
import Definitions.hex_9a.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLogPeriodFamilyStatement
import Definitions.hex_1a.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FamilyExpLogCoverBoundStatement
import Definitions.hex_5c.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianPartFactorsThroughStatement
import Definitions.hex_a7.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsDvrThroughDiscPointStatement
import Definitions.hex_d2.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PolarizedAbelianPartPrincipalStatement
import Definitions.hex_75.hex_79.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolUnifPeriodMatrixLeftStatement
import Definitions.hex_c6.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsDerivAt0ZeroOfFixed
import Definitions.hex_77.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolUnifPeriodMatrixMiddleStatement
import Definitions.hex_ae.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolUnifPeriodMatrixRightStatement
import Definitions.hex_ca.hex_80.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrincipalNearBoundary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.QuotLoc

theorem GlobalTheory.CompanionTheory.Ar.QuotLoc.exists_pull_form {g g' : ℕ} (ℓ : (Fin g → ℂ) →ₗ[ℂ] (Fin g' → ℂ)) (Hm : Matrix (Fin g') (Fin g') ℂ) (hH : Hm.IsHermitian) :
    ∃ Hb : Matrix (Fin g) (Fin g) ℂ, Hb.IsHermitian ∧ (∀ x y, x ⬝ᵥ Hb *ᵥ star y = ℓ x ⬝ᵥ Hm *ᵥ star (ℓ y)) ∧
      ∀ y, ℓ y = 0 → Hb *ᵥ star y = 0 := by sorry
