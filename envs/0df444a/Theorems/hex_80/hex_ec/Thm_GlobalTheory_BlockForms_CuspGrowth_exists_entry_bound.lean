-- Prove2me | Theorems.hex_80.hex_ec.Thm_GlobalTheory_BlockForms_CuspGrowth_exists_entry_bound
-- name    : GlobalTheory.BlockForms.CuspGrowth.exists_entry_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:48:19.769839+00:00
-- url     : https://prove2.me/theorems/80ecca73-f07b-5e4a-b230-90da001347ac
-- title:
--   Cusp Growth: exists entry bound
-- statement:
--   The Cusp Growth construction uses the exists entry bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspBlockConstantTermVanishing.lean#L110-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspBlockConstantTermVanishing.lean#L110-L138

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_99.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsGenericIffIsGenericFor_8a4406ca3ef79c9c
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittRankLeSkewSignature
import Definitions.hex_3b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSplitChartSplitChart
import Definitions.hex_ca.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureFundDomLtTop
import Definitions.hex_77.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripSizesSum
import Definitions.hex_a2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockEmb
import Definitions.hex_2d.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplMapSplitProj
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_42.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsFurtherExtra
import Definitions.hex_e1.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspBlockConstantTermVanishing
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a3.hex_d7.Thm_GlobalTheory_CuspRep_continuous_infEq
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
  GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability GlobalTheory.CuspBlock GlobalTheory.LFun.SplitTie
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open Formalism.UG (cT bc)
open scoped TensorProduct NNReal
noncomputable section
open GlobalTheory GlobalTheory.BlockForms GlobalTheory.BlockForms.CuspGrowth
open GlobalTheory.CuspRep (Ad Cinf sInf infEq continuous_infEq infGL toL)
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

theorem GlobalTheory.BlockForms.CuspGrowth.exists_entry_bound (f : Ad E →+* ℂ) (hf : Continuous f) (d : ℕ) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ (y : GL (Fin d) (Cinf E)) (a b : Fin d), ‖f ((infGL E d y).1 a b)‖ ≤ c * GlobalTheory.CuspRep.height y := by sorry
