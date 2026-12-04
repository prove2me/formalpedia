-- Prove2me | Theorems.hex_da.hex_49.Thm_GlobalTheory_CAConjBdd_finEmb_compFin_cA
-- name    : GlobalTheory.CAConjBdd.finEmb_compFin_cA
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:57:26.236478+00:00
-- url     : https://prove2.me/theorems/da49f35c-8faf-5904-8cc4-88ac6bf32e67
-- title:
--   CAConj Bdd: fin Emb comp Fin c A
-- statement:
--   The CAConj Bdd construction uses the fin Emb comp Fin c A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjMemBoundedAdeles.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjMemBoundedAdeles.lean#L11-L16

import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
import Definitions.hex_81.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjMemBoundedAdeles
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.QhtUnip
open GlobalTheory GlobalTheory.CAConjBdd
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.CAConjBdd.finEmb_compFin_cA (σ : E →ₐ[F] E) (v : Pl F) (τ : E →ₐ[F] FvBar F v) (z : AE F E) :
    finEmb F v τ (compFin F E v (cA σ z)) = finEmb F v (τ.comp σ) (compFin F E v z) := by sorry
