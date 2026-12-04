-- Prove2me | Theorems.hex_c3.hex_c9.Thm_GlobalTheory_CAConjBdd_cA_mem_bddA
-- name    : GlobalTheory.CAConjBdd.cA_mem_bddA
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:57:28.305087+00:00
-- url     : https://prove2.me/theorems/c3c9aed1-7bcf-531d-87b3-283b3926734d
-- title:
--   CAConj Bdd: c A mem bdd A
-- statement:
--   The CAConj Bdd construction uses the c A mem bdd A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjMemBoundedAdeles.lean#L30-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjMemBoundedAdeles.lean#L30-L37

import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
import Definitions.hex_81.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjMemBoundedAdeles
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

theorem GlobalTheory.CAConjBdd.cA_mem_bddA (σ : E →ₐ[F] E) {S : Finset (Pl F)} {c : ℝ≥0} {z : AE F E} (hz : z ∈ bddA E S c) :
    cA σ z ∈ bddA E S c := by sorry
