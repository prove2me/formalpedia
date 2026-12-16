-- Prove2me | Theorems.hex_6a.hex_01.Thm_GlobalTheory_ConjFock_cj_add
-- name    : GlobalTheory.ConjFock.cj_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:27:22.289537+00:00
-- url     : https://prove2.me/theorems/6a01a2e5-b06d-5047-bb84-b71c95a91c3d
-- title:
--   Conj Fock: cj add
-- statement:
--   The Conj Fock construction uses the cj add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockConjugatesSpanDepthData.lean#L32-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockConjugatesSpanDepthData.lean#L32-L33

import Mathlib
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_34.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameFunctionalKillsFockVacuumRealTranslatesStatement
import Definitions.hex_ea.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameFunctionalVacuumIrreducibilityStatement
import Definitions.hex_ae.hex_93.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergCommutantPermutesFirstRowCosetVectorsStatement
import Definitions.hex_fb.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaHeisenbergConjugationNegHermitianSpace
import Definitions.hex_3a.hex_20.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_SymplOHSmulRight
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_7a.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitLocalPlaceLocalModelsLinearSubspace
import Definitions.hex_ba.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilActionNegPairPureTensorFock
import Definitions.hex_bc.hex_61.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockConjugatesSpanDepthData
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_16.hex_f7.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_cj_add
import Theorems.hex_d4.hex_ba.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_cj_add
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_10.hex_ec.Thm_Formalism_L2_Th1_E_AnaSys_Rd_id
import Theorems.hex_3d.hex_1c.Thm_Formalism_L2_Th1_F_TaylorWp_T_id
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_62.hex_bf.Thm_GlobalTheory_ThetaConj_cj_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Asc
noncomputable section
open GlobalTheory GlobalTheory.ConjFock
variable {D : D7}
open GlobalTheory.IndefiniteRowSideFullHecke.ConjugateAdjointDagger (cj)

theorem GlobalTheory.ConjFock.cj_add {X : Type} (f g : X → ℂ) : cj id (f + g) = cj id f + cj id g := by sorry
