-- Prove2me | Theorems.hex_7d.hex_fe.Thm_GlobalTheory_ZarhinKer_kerM_mul_bar_kerN
-- name    : GlobalTheory.ZarhinKer.kerM_mul_bar_kerN
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:12:52.944882+00:00
-- url     : https://prove2.me/theorems/7dfe97a7-85b9-5804-bb1a-f53c530e76bf
-- title:
--   Zarhin Ker: ker M mul bar ker N
-- statement:
--   The Zarhin Ker construction uses the ker M mul bar ker N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZarhinPolarisationUnitKernelLeKernel.lean#L29-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZarhinPolarisationUnitKernelLeKernel.lean#L29-L37

import Mathlib
import Definitions.hex_d0.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsQProjOverCompImmersion
import Definitions.hex_81.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormMulTransposeMulFormInvMem
import Definitions.hex_a5.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolUnitNeZero
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_42.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGlueRigidifiedLineBundlesCover
import Definitions.hex_08.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveModel
import Definitions.hex_31.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZarhinPolarisationUnitKernelLeKernel
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.SiegelTor GlobalTheory.EndLoc
noncomputable section
open GlobalTheory GlobalTheory.ZarhinKer
open Matrix GlobalTheory.ZarhinFam

theorem GlobalTheory.ZarhinKer.kerM_mul_bar_kerN {d : ℕ} (hd : 0 < d) : kerM d * bar d (kerN d) = idem d := by sorry
