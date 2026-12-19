-- Prove2me | Theorems.hex_87.hex_cf.Thm_P2M_GlobalTheory_ConeBNZ_pure_smul__715539f8eae8
-- name    : P2M_GlobalTheory_ConeBNZ_pure_smul__715539f8eae8
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T15:38:34.798001+00:00
-- url     : https://prove2.me/theorems/87cf4b86-9374-551a-9ed9-34ed7b7e6d30
-- title:
--   P2 M Global Theory Cone BNZ pure smul  715539f8eae8: P2 M Global Theory Cone BNZ pure smul  715539f8eae8
-- statement:
--   The P2 M Global Theory Cone BNZ pure smul  715539f8eae8 construction uses the P2 M Global Theory Cone BNZ pure smul  715539f8eae8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBTripleEigenFactor.lean#L41-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBTripleEigenFactor.lean#L41-L43

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_91.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinPartNeZero
import Definitions.hex_4f.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementSkewCmStatement
import Definitions.hex_c8.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaStabilizerExistsStatement
import Definitions.hex_02.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftLinearCombinationStatement
import Definitions.hex_8e.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftLeftInvariantAltBis
import Definitions.hex_37.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalComponentsSchwartzMembershipStatement
import Definitions.hex_51.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriplePairPeriodIdentityCaseBStatement
import Definitions.hex_1a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriplePairPeriodIdentityCaseBTwo
import Definitions.hex_aa.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTripleConfigRestrictionStatement
import Definitions.hex_bd.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTripleConfigGlobalIdentity
import Definitions.hex_4b.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBTripleEigenFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ConeBNZ
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_ConeBNZ_pure_smul__715539f8eae8 {κ : Type} [Fintype κ] (c : ℂ) (x : SInf F κ) (φ : ∀ v : Pl F, (κ → Fv F v) → ℂ) :
    pure (c • x) φ = c • pure x φ := by sorry

alias «GlobalTheory».«ConeBNZ».«pure_smul'» := P2M_GlobalTheory_ConeBNZ_pure_smul__715539f8eae8
