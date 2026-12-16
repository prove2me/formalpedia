-- Prove2me | Theorems.hex_a7.hex_2f.Thm_GlobalTheory_BdDim_SiegSpec_exists_level
-- name    : GlobalTheory.BdDim.SiegSpec.exists_level
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:26:03.535326+00:00
-- url     : https://prove2.me/theorems/a72f6a58-d45f-5518-a7a5-fc4b8cd42fcd
-- title:
--   Sieg Spec: exists level
-- statement:
--   The Sieg Spec construction uses the exists level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAlgClosedDescentFibre.lean#L64-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAlgClosedDescentFibre.lean#L64-L70

import Mathlib
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfRingHom
import Definitions.hex_7a.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFibrePointPolarizedStatement
import Definitions.hex_13.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDomainLiftPolarizedVarietyStatement
import Definitions.hex_12.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranscendenceBoundSpecializesStatement
import Definitions.hex_58.hex_61.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelStructurePullback
import Definitions.hex_ad.hex_15.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveBaseChangeComp
import Definitions.hex_b1.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsQProjOverOfIsIso
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_71.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_NotGoodClassZeroSucc
import Definitions.hex_d8.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgClosedDescentFibre
import Theorems.hex_71.hex_d6.Thm_GlobalTheory_Ex_FibIso_exists_level
import Theorems.hex_2f.hex_de.Thm_GlobalTheory_ExpCmp_exists_level
import Theorems.hex_8b.hex_ce.Thm_GlobalTheory_LN_PreUnique_exists_level
import Theorems.hex_dd.hex_f5.Thm_GlobalTheory_LevelPullIso_exists_level
import Theorems.hex_c1.hex_15.Thm_GlobalTheory_SS_MaxUnr_exists_level
import Theorems.hex_da.hex_47.Thm_GlobalTheory_SiegPt_exists_level
import Theorems.hex_cb.hex_8d.Thm_GlobalTheory_ThetaSysOfObj_exists_level
import Theorems.hex_11.hex_7a.Thm_GlobalTheory_TripleTheta_exists_level
import Theorems.hex_16.hex_36.Thm_GlobalTheory_UT_PullDescent_exists_level
import Theorems.hex_63.hex_e3.Thm_GlobalTheory_UU_TwistNonvan_exists_level
import Theorems.hex_7b.hex_6c.Thm_GlobalTheory_ZH_LabelKernel_exists_level

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.BdDim GlobalTheory.SiegelTor GlobalTheory.ZM GlobalTheory.CM GlobalTheory.Models
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.BdDim GlobalTheory.BdDim.SiegSpec

theorem GlobalTheory.BdDim.SiegSpec.exists_level (V : Type) [CommRing V] [IsLocalRing V] : ∃ m : ℕ, 3 ≤ m ∧ Odd m ∧ IsUnit (m : V) := by sorry
