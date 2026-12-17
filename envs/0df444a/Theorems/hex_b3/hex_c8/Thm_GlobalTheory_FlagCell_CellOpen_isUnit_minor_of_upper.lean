-- Prove2me | Theorems.hex_b3.hex_c8.Thm_GlobalTheory_FlagCell_CellOpen_isUnit_minor_of_upper
-- name    : GlobalTheory.FlagCell.CellOpen.isUnit_minor_of_upper
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:22:26.60992+00:00
-- url     : https://prove2.me/theorems/b3c8986b-4608-5c36-8db1-07ff10d5bf34
-- title:
--   Cell Open: is Unit minor of upper
-- statement:
--   The Cell Open construction uses the is Unit minor of upper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagBundleCarriesBaseChange.lean#L79-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagBundleCarriesBaseChange.lean#L79-L87

import Mathlib
import Definitions.hex_eb.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqCurve
import Definitions.hex_4c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjacentPullPull
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_45.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniREqUni
import Definitions.hex_00.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFlagBundleIff
import Definitions.hex_2b.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagLocallyAdaptedAffineFrame
import Definitions.hex_81.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnipotentTriangularFactorStatement
import Definitions.hex_98.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeadingMinorsUnipotentMulStatement
import Definitions.hex_e5.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CarriedFlagTriangularFrameStatement
import Definitions.hex_3c.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagFramesTriangularChangeStatement
import Definitions.hex_37.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriangularChangeSpansFlagStatement
import Definitions.hex_b6.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleCarriesBaseChange
import Theorems.hex_30.hex_46.Thm_GlobalTheory_FlagChain_IsCov_id
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_2e.hex_d4.Thm_ReciprocityTheory_L2DbarEstimates_F_dens

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.MixDens GlobalTheory.CovTest
open GlobalTheory.FlagFibre (Low uni dens)
open ReciprocityTheory.L2DbarEstimates (V cHess)
open scoped ContDiff ComplexOrder Classical
open GlobalTheory.FlagCell GlobalTheory.FlagConnect
set_option autoImplicit false
noncomputable section
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM)
open GlobalTheory GlobalTheory.FlagCell GlobalTheory.FlagCell.CellOpen

theorem GlobalTheory.FlagCell.CellOpen.isUnit_minor_of_upper {R : Type} [CommRing R] {m : ℕ} (M : Matrix (Fin m) (Fin m) R)
    (hM : M.BlockTriangular id) (hd : IsUnit M.det) (l : Fin (m + 1)) :
    IsUnit (M.submatrix (Fin.castLE l.is_le) (Fin.castLE l.is_le)).det := by sorry
