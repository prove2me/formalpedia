-- Prove2me | Theorems.hex_9c.hex_04.Thm_GlobalTheory_KInfPolV_polLe_stable
-- name    : GlobalTheory.KInfPolV.polLe_stable
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:02:36.327672+00:00
-- url     : https://prove2.me/theorems/9c044bad-1ee5-589b-bdae-9904b25676dd
-- title:
--   KInf Pol V: pol Le stable
-- statement:
--   The KInf Pol V construction uses the pol Le stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KInfinityPreservesPolynomialDegree.lean#L24-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KInfinityPreservesPolynomialDegree.lean#L24-L142

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_a2.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFinsetOfEventually
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DOpMemDStep
import Definitions.hex_59.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActsDIffDOp
import Definitions.hex_e5.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchOperatorCompactUnitaryW
import Definitions.hex_84.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationUnitaryEquiv
import Definitions.hex_8c.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanWeilOperatorTransportsHeisenbergLineD
import Definitions.hex_c3.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KInfinityPreservesPolynomialDegree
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
noncomputable section
open GlobalTheory GlobalTheory.KInfPolV
open GlobalTheory.ThK.EvAt0.PolD

theorem GlobalTheory.KInfPolV.polLe_stable : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), GlobalTheory.FunPr.Hypotheses₂ →
    ∀ (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' →
    ∀ k ∈ KInf σ G.V B.emb, ∀ (m : ℕ), ∀ h ∈ GlobalTheory.FockKFin.polLe G.M B.emb m, locOpInf (om (k, 1)) h ∈ GlobalTheory.FockKFin.polLe G.M B.emb m := by sorry
