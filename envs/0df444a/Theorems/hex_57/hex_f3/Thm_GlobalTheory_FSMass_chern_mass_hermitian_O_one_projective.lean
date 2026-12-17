-- Prove2me | Theorems.hex_57.hex_f3.Thm_GlobalTheory_FSMass_chern_mass_hermitian_O_one_projective
-- name    : GlobalTheory.FSMass.chern_mass_hermitian_O_one_projective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:01:21.864207+00:00
-- url     : https://prove2.me/theorems/57f3d120-d398-5188-bd62-521359d890ec
-- title:
--   FSMass: chern mass hermitian O one projective
-- statement:
--   The FSMass construction uses the chern mass hermitian O one projective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernFormFubiniStudyTotal.lean#L19-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernFormFubiniStudyTotal.lean#L19-L47

import Mathlib
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticOnNhdFinChartIff
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_cc.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsProjSpaceStandardChartFubiniStudyStatement
import Definitions.hex_fb.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FubiniStudyHessianDeterminantRealPartStatement
import Definitions.hex_f4.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralFubiniStudyDensityEqOneStatement
import Definitions.hex_01.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernPartComplementDenseOpenNullFieldStatement
import Definitions.hex_3e.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernFormFubiniStudyTotal
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.AnForm.M
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.ProjVar
set_option autoImplicit false
open GlobalTheory GlobalTheory.FSMass

theorem GlobalTheory.FSMass.chern_mass_hermitian_O_one_projective : ∀ N : ℕ, ((ProjSpace.hermitianTwistingSheaf ℂ N).φ (RingHom.id ℂ)).chernPart N 1 Set.univ = 1 ∧ ((ProjSpace.hermitianTwistingSheaf ℂ N).φ (RingHom.id ℂ)).chernPart N (-1) Set.univ = 0 := by sorry
