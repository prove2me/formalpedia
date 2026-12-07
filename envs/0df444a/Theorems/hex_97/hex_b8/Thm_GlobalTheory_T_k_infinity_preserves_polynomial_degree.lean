-- Prove2me | Theorems.hex_97.hex_b8.Thm_GlobalTheory_T_k_infinity_preserves_polynomial_degree
-- name    : GlobalTheory.T.k_infinity_preserves_polynomial_degree
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:45:48.38715+00:00
-- url     : https://prove2.me/theorems/97b8142e-ba10-53da-be92-13253835e3f1
-- title:
--   T: k infinity preserves polynomial degree
-- statement:
--   The T construction uses the k infinity preserves polynomial degree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KInfinityPreservesPolynomialDegreeStatement.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KInfinityPreservesPolynomialDegreeStatement.lean#L16-L19

import Mathlib
import Definitions.hex_c3.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KInfinityPreservesPolynomialDegree
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_a2.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFinsetOfEventually
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DOpMemDStep
import Definitions.hex_06.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KInfinityPreservesPolynomialDegreeStatement
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.ConeEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
open Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.k_infinity_preserves_polynomial_degree : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), GlobalTheory.FunPr.Hypotheses₂ →
    ∀ (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' →
    ∀ k ∈ KInf σ G.V B.emb, ∀ (m : ℕ), ∀ h ∈ GlobalTheory.FockKFin.polLe G.M B.emb m, locOpInf (om (k, 1)) h ∈ GlobalTheory.FockKFin.polLe G.M B.emb m := by sorry
