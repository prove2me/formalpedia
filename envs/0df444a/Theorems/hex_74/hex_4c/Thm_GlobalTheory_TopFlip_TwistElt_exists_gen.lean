-- Prove2me | Theorems.hex_74.hex_4c.Thm_GlobalTheory_TopFlip_TwistElt_exists_gen
-- name    : GlobalTheory.TopFlip.TwistElt.exists_gen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T17:40:48.178676+00:00
-- url     : https://prove2.me/theorems/744c2fd8-6970-5521-8f98-dc1d4ac78f13
-- title:
--   Twist Elt: exists gen
-- statement:
--   The Twist Elt construction uses the exists gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteUnitarySelfDualLatticeGridDoubling.lean#L79-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteUnitarySelfDualLatticeGridDoubling.lean#L79-L127

import Mathlib
import Definitions.hex_5c.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMixModelB
import Definitions.hex_d2.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAwayUnitOfPowEqOne
import Definitions.hex_9e.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CoreChainAdjointLatticeExchange
import Definitions.hex_1c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PolarisationTwistLatticeSelfDualSameStabilisers
import Definitions.hex_f2.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OrthogonalSumSelfDualExists
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO
import Definitions.hex_d3.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIdeleGenerator
import Definitions.hex_b8.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimeDvdAbsNormHalfDifferent
import Definitions.hex_50.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DepthLatticeGridRowLocalEqCompletedHomLattice
import Definitions.hex_68.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatSelfDualOfUnimod
import Definitions.hex_dc.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteUnitarySelfDualLatticeGridDoubling
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_12.hex_27.Thm_Formalism_L2_Ker_exists_gen
import Theorems.hex_b4.hex_7c.Thm_GlobalTheory_AutFunCounterexample_exists_gen
import Theorems.hex_4a.hex_16.Thm_GlobalTheory_FieldDescentGen_exists_gen
import Theorems.hex_c3.hex_f2.Thm_GlobalTheory_FinPl_FrameLat_exists_gen
import Theorems.hex_f6.hex_54.Thm_GlobalTheory_FinPl_LocGen_exists_gen
import Theorems.hex_59.hex_3f.Thm_GlobalTheory_GLp_Model_exists_gen
import Theorems.hex_95.hex_1a.Thm_GlobalTheory_IdealGenerator_exists_gen
import Theorems.hex_ff.hex_3b.Thm_GlobalTheory_InertTrivial_exists_gen
import Theorems.hex_01.hex_42.Thm_GlobalTheory_KS_DlogPol_exists_gen
import Theorems.hex_c7.hex_9a.Thm_GlobalTheory_Ker_HatLat_exists_gen
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_3d.hex_98.Thm_GlobalTheory_TameLabel_exists_gen
import Theorems.hex_b2.hex_dc.Thm_GlobalTheory_TamePow_exists_gen
import Theorems.hex_0b.hex_99.Thm_GlobalTheory_ThetaBundleSym_exists_gen
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_11.hex_35.Thm_P2M_Formalism_BasicNotions_Examples__Tame_exists_gen_d76d46e0bcba
import Theorems.hex_a6.hex_a1.Thm_PI_WAU_B_exists_gen
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_72.hex_ae.Thm_ReciprocityTheory_ChartRestriction_L3_WA_BE_exists_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta Formalism.L2.DIV IsDedekindDomain NumberField MeasureTheory Matrix
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest GlobalTheory.SqTop GlobalTheory.SqTower GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames GlobalTheory.ChainFr GlobalTheory.SquareDict GlobalTheory.SquareComm GlobalTheory.BigNZ GlobalTheory.FlipMatch GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation (spV spW spW₁ spV₁ Num IsTripleOf IsDatumA IsDatumB incM)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chars Rep Acts SInf At piW psiLoc chrW)
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.TopFlip
open scoped nonZeroDivisors
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open GlobalTheory GlobalTheory.TopFlip GlobalTheory.TopFlip.TwistElt
open GlobalTheory.LatExchPf GlobalTheory.IdemSupport
variable {D : D7}

theorem GlobalTheory.TopFlip.TwistElt.exists_gen (B : Ideal (𝓞 D.host.E)) (hB : B ≠ ⊥) : ∃ a a' : EAf D, a * a' = 1 ∧ Clears a' (B : FI D) ∧
    Clears a (B : FI D)⁻¹ ∧ ∀ Q : Pl D.host.E, ¬ Q.asIdeal ∣ B → cpt Q a = 1 := by sorry
