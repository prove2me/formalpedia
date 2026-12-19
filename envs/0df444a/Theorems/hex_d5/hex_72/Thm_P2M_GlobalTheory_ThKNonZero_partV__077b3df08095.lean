-- Prove2me | Theorems.hex_d5.hex_72.Thm_P2M_GlobalTheory_ThKNonZero_partV__077b3df08095
-- name    : P2M_GlobalTheory_ThKNonZero_partV__077b3df08095
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T23:31:55.350481+00:00
-- url     : https://prove2.me/theorems/d5727cc4-0810-5753-a1ee-f9b61791df63
-- title:
--   P2 M Global Theory Th KNon Zero part V  077b3df08095: P2 M Global Theory Th KNon Zero part V  077b3df08095
-- statement:
--   The P2 M Global Theory Th KNon Zero part V  077b3df08095 construction uses the P2 M Global Theory Th KNon Zero part V  077b3df08095 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AnalyticNonvanishing.lean#L47-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AnalyticNonvanishing.lean#L47-L69

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_2a.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaEvaluationZeroConeStatement
import Definitions.hex_77.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTowerPropertiesStatement
import Definitions.hex_4a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroThetaLiftAnisotropicStatement
import Definitions.hex_2d.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroDualThetaLiftStatement
import Definitions.hex_b3.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBTripleCompatibilityStatement
import Definitions.hex_04.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigATripleCompatibilityStatement
import Definitions.hex_8e.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroThetaLiftRelevantSpaceStatement
import Definitions.hex_4c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroDualThetaLiftRelevantStatement
import Definitions.hex_b1.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroThetaLiftSoTypeStatement
import Definitions.hex_97.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticNonvanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThKNonZero
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK

theorem P2M_GlobalTheory_ThKNonZero_partV__077b3df08095 (hK : KP) : ∀ n : ℕ, ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E)
    (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' → G.q = 0 → G.p = n → ∃ Φ' ∈ PolData B G.M', G.M'.I om' Φ' ≠ 0 := by sorry

alias «GlobalTheory».«ThKNonZero».«partV'» := P2M_GlobalTheory_ThKNonZero_partV__077b3df08095
