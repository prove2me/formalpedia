-- Prove2me | Theorems.hex_89.hex_6f.Thm_P2M_GlobalTheory_ExtDatTheta_mul_nsmul_comm__0b42d1985c25
-- name    : P2M_GlobalTheory_ExtDatTheta_mul_nsmul_comm__0b42d1985c25
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T07:51:19.539234+00:00
-- url     : https://prove2.me/theorems/896fb2aa-07f5-5ddf-8fec-7e47f60cdedb
-- title:
--   P2 M Global Theory Ext Dat Theta mul nsmul comm  0b42d1985c25: P2 M Global Theory Ext Dat Theta mul nsmul comm  0b42d1985c25
-- statement:
--   The P2 M Global Theory Ext Dat Theta mul nsmul comm  0b42d1985c25 construction uses the P2 M Global Theory Ext Dat Theta mul nsmul comm  0b42d1985c25 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsThetaAtExtDat.lean#L56-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsThetaAtExtDat.lean#L56-L57

import Mathlib
import Definitions.hex_81.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StepVecCongr
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_02.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdemSumMulOfSubset
import Definitions.hex_48.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulMemLatO
import Definitions.hex_13.hex_a7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceLatDualIiiOf
import Definitions.hex_6d.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaAtSeesawProductDatumEqVacuumCombinations
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_9b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsThetaAtExtDat
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim GlobalTheory.FlipRun GlobalTheory.ChainCol
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open Classical
noncomputable section
open GlobalTheory GlobalTheory.ExtDatTheta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {m n : ℕ}

theorem P2M_GlobalTheory_ExtDatTheta_mul_nsmul_comm__0b42d1985c25 (a x : AE D) (k : ℕ) : a * (k • x) = k • (a * x) := by sorry

alias «GlobalTheory».«ExtDatTheta».«mul_nsmul_comm'» := P2M_GlobalTheory_ExtDatTheta_mul_nsmul_comm__0b42d1985c25
