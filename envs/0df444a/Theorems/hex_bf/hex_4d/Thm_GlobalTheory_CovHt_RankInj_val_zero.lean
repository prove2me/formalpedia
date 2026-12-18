-- Prove2me | Theorems.hex_bf.hex_4d.Thm_GlobalTheory_CovHt_RankInj_val_zero
-- name    : GlobalTheory.CovHt.RankInj.val_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-17T21:58:40.412024+00:00
-- url     : https://prove2.me/theorems/bf4d1619-fe67-50a3-812a-8737340cbf06
-- title:
--   Rank Inj: val zero
-- statement:
--   The Rank Inj construction uses the val zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspFormRankLeSections.lean#L80-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspFormRankLeSections.lean#L80-L83

import Mathlib
import Definitions.hex_76.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeVolSlopeOfTendsto
import Definitions.hex_c5.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagComponentsBijectModuliComponentsStatement
import Definitions.hex_fc.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArcZeroCuspSec
import Definitions.hex_10.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TendstoPowMulExp
import Definitions.hex_90.hex_21.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueRuleOfRegular
import Definitions.hex_b3.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFrPtOfEigFrame
import Definitions.hex_27.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ThetaDictionaryComparison
import Definitions.hex_f9.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CanonicalExponents
import Definitions.hex_46.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComponentsPeterssonOrthogonalAndMasses
import Definitions.hex_38.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormRankLeSections
import Theorems.hex_73.hex_3f.Thm_GlobalTheory_Adelic_LinSys_val_zero
import Theorems.hex_c0.hex_ab.Thm_GlobalTheory_AnalyticHom_val_zero
import Theorems.hex_e9.hex_9b.Thm_GlobalTheory_SplitTorus_val_zero
import Theorems.hex_b9.hex_94.Thm_GlobalTheory_UT_PsiPull_Normd_val_zero
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_d9.hex_20.Thm_GlobalTheory_ZH_RatModel_val_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField Filter Topology
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.BdArc
open ReciprocityTheory.ChartRestriction.G.FD (Data Frame Bor rmul lact mat col dmin Wt)
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.RankInj
open GlobalTheory.AllWt GlobalTheory.CovHt.Link
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ}

theorem GlobalTheory.CovHt.RankInj.val_zero {Φ : s.Flag} (k : s.Comp) : (Φ.C k).val 0 = 0 := by sorry
