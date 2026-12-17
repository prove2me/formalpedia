-- Prove2me | Theorems.hex_b8.hex_71.Thm_GlobalTheory_ZarhinFam_bar_formPolUnit_mul_idem
-- name    : GlobalTheory.ZarhinFam.bar_formPolUnit_mul_idem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:12:14.889701+00:00
-- url     : https://prove2.me/theorems/b871ef76-3ef8-5a50-a7eb-6aab7ae6c460
-- title:
--   Zarhin Fam: bar form Pol Unit mul idem
-- statement:
--   The Zarhin Fam construction uses the bar form Pol Unit mul idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZarhinPolarisationKernelLeUnitKernel.lean#L29-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZarhinPolarisationKernelLeUnitKernel.lean#L29-L39

import Mathlib
import Definitions.hex_d0.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsQProjOverCompImmersion
import Definitions.hex_81.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormMulTransposeMulFormInvMem
import Definitions.hex_a5.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolUnitNeZero
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_25.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZarhinPolarisationKernelLeUnitKernel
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
open GlobalTheory GlobalTheory.ZarhinFam
open Matrix

theorem GlobalTheory.ZarhinFam.bar_formPolUnit_mul_idem {d : ℕ} (hd : 0 < d) : bar d (formPolUnit d) * idem d = bar d (formPolUnit d) := by sorry
