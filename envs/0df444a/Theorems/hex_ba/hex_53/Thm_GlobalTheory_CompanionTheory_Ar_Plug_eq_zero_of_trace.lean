-- Prove2me | Theorems.hex_ba.hex_53.Thm_GlobalTheory_CompanionTheory_Ar_Plug_eq_zero_of_trace
-- name    : GlobalTheory.CompanionTheory.Ar.Plug.eq_zero_of_trace
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:53:24.082127+00:00
-- url     : https://prove2.me/theorems/ba53e679-5f59-5d1e-ae8c-2c00f852081f
-- title:
--   Plug: eq zero of trace
-- statement:
--   The Plug construction uses the eq zero of trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GenericFrameComponentBound.lean#L234-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GenericFrameComponentBound.lean#L234-L258

import Mathlib
import Definitions.hex_63.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ModelSmall
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_91.hex_b8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IsMultiHomogXpow
import Definitions.hex_6b.hex_14.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StrictWeightGrowthBoundStatement
import Definitions.hex_5b.hex_21.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_WeightThresholdLimitCoefficientsStatement
import Definitions.hex_9c.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DegreeGenericOfDegree
import Definitions.hex_27.hex_56.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NefPolarization
import Definitions.hex_7f.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNefOnGenericOfSemipos
import Definitions.hex_03.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionSupBound
import Definitions.hex_27.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNefAmpleGeneric
import Definitions.hex_e4.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftBirationalAmple
import Definitions.hex_0a.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyBridgeFull
import Definitions.hex_2b.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PFibreNormDehomRoots
import Definitions.hex_d4.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericFrameComponentBound
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_0c.hex_37.Thm_GlobalTheory_CharRead_eq_zero_of_trace
import Theorems.hex_d5.hex_35.Thm_GlobalTheory_FrameFibre_eq_zero_of_trace
import Theorems.hex_82.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_TraceNormBounds_eq_zero_of_trace
import Theorems.hex_ea.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_eq_zero_of_trace
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Plug
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem GlobalTheory.CompanionTheory.Ar.Plug.eq_zero_of_trace {L : Type} [Field L] [CharZero L] (φ : L →+* Ω) (d : ℕ)
    (hd : letI := φ.toAlgebra; Module.finrank L Ω = d) (hd0 : 0 < d) (f : Fin d → Ω)
    (hf : ∀ a : Fin d → L, ∑ i, φ (a i) * f i = 0 → a = 0) (x : Ω)
    (hx : letI := φ.toAlgebra; ∀ i, Algebra.trace L Ω (x * f i) = 0) : x = 0 := by sorry
