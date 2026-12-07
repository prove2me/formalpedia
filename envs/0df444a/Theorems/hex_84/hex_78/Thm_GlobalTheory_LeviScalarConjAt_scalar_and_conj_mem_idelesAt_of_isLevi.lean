-- Prove2me | Theorems.hex_84.hex_78.Thm_GlobalTheory_LeviScalarConjAt_scalar_and_conj_mem_idelesAt_of_isLevi
-- name    : GlobalTheory.LeviScalarConjAt.scalar_and_conj_mem_idelesAt_of_isLevi
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:14:08.996417+00:00
-- url     : https://prove2.me/theorems/8478c2e6-3db5-5f13-bb5d-cb0c95309b78
-- title:
--   Levi Scalar Conj At: scalar and conj mem ideles At of is Levi
-- statement:
--   The Levi Scalar Conj At construction uses the scalar and conj mem ideles At of is Levi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviTorusMemIdelesAtPlace.lean#L12-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviTorusMemIdelesAtPlace.lean#L12-L26

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_05.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScalarMemIdelesAtOfIsLevi
import Definitions.hex_f2.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviTorusMemIdelesAtPlace
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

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
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.LeviScalarConjAt

theorem GlobalTheory.LeviScalarConjAt.scalar_and_conj_mem_idelesAt_of_isLevi :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ)
    (G : Geo σ (b + 2) a') (G₁ : Geo σ b a') (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' →
    ∀ (v : Pl F) t (h₁ : UA σ G₁.W.J) m, IsLevi H' t h₁ m → m ∈ UAt σ G.W (evFin F v) →
      t ∈ idelesAt E (evFin F v) ∧ Units.map (cA σ : AE F E →* AE F E) t ∈ idelesAt E (evFin F v) := by sorry
