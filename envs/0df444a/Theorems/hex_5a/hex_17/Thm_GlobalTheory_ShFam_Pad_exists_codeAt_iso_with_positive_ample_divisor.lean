-- Prove2me | Theorems.hex_5a.hex_17.Thm_GlobalTheory_ShFam_Pad_exists_codeAt_iso_with_positive_ample_divisor
-- name    : GlobalTheory.ShFam.Pad.exists_codeAt_iso_with_positive_ample_divisor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:40:02.665404+00:00
-- url     : https://prove2.me/theorems/5a17cb88-aa7e-5d4e-bef2-d839f1ade3b0
-- title:
--   Pad: exists code At iso with positive ample divisor
-- statement:
--   The Pad construction uses the exists code At iso with positive ample divisor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ScaledTwistingSheafSpec.lean#L428-L433
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ScaledTwistingSheafSpec.lean#L428-L433

import Mathlib
import Definitions.hex_77.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LineModel
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_d1.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MeetsOpensOfSeparatesSections
import Definitions.hex_59.hex_9f.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_DivSheaf
import Definitions.hex_b6.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullGenLBIsGen
import Definitions.hex_5c.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ScaledTwistingSheafSpec
import Theorems.hex_dd.hex_0c.Thm_GlobalTheory_Cartier_CartierDiv_IsEqn_neg
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_ac.hex_ab.Thm_GlobalTheory_IsGradedMap_neg
import Theorems.hex_2b.hex_cc.Thm_GlobalTheory_ProjVar_Var_HasVal_neg
import Theorems.hex_eb.hex_04.Thm_GlobalTheory_ThetaBundleSym_HasFactor_neg
import Theorems.hex_da.hex_bf.Thm_GlobalTheory_ThetaModelGroup_IsLevel_neg
import Theorems.hex_61.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.LocM GlobalTheory.Toroidal
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Pad
variable {D : D7} {A : Amb D} {N j : ℕ}

theorem GlobalTheory.ShFam.Pad.exists_codeAt_iso_with_positive_ample_divisor {S : Sig A N j} {κ : Lv A} (s : FinalTheorems S κ) :
    ∃ (Z : CodeAt S κ) (e : s.T.Z.X ≅ Z.X) (B : CDiv Z.X), Z.Iso s.T.Z e ∧ B.pos.comap e.hom = s.T.BD.idealSheaf ∧
      B.neg = ⊤ ∧ B.Eff ∧ Z.PosBd B ∧ Z.AmpleHodge s.T.m0 B := by sorry
