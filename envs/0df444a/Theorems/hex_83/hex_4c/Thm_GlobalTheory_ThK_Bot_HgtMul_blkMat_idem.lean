-- Prove2me | Theorems.hex_83.hex_4c.Thm_GlobalTheory_ThK_Bot_HgtMul_blkMat_idem
-- name    : GlobalTheory.ThK.Bot.HgtMul.blkMat_idem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:30:05.285505+00:00
-- url     : https://prove2.me/theorems/834cf9cd-e6fb-55ff-a890-fe749041aa36
-- title:
--   Hgt Mul: blk Mat idem
-- statement:
--   The Hgt Mul construction uses the blk Mat idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingHeightFunctionInvariant.lean#L41-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingHeightFunctionInvariant.lean#L41-L50

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_a2.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFinsetOfEventually
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_91.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompMemOfIsStab
import Definitions.hex_ed.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleCharacterNormEulerFactorization
import Definitions.hex_4b.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingEmbeddingSkewHermitian
import Definitions.hex_c6.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingHeightFunctionInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot GlobalTheory.ThK.ConeEuler
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Bot GlobalTheory.ThK.Bot.HgtMul
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThK.Bot.HgtMul.blkMat_idem {A : Type} [CommRing A] [Algebra (AF F) A] {n : ℕ} (ε : AF F) (G : Matrix (Fin n) (Fin n) A) :
    ε • blkMat finSumFinEquiv G (1 : Matrix (Fin n) (Fin n) A) + (1 - ε) • (1 : Matrix (Fin (n + n)) (Fin (n + n)) A) =
      blkMat finSumFinEquiv (ε • G + (1 - ε) • 1) 1 := by sorry
