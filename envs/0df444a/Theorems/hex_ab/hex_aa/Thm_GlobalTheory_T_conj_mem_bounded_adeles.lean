-- Prove2me | Theorems.hex_ab.hex_aa.Thm_GlobalTheory_T_conj_mem_bounded_adeles
-- name    : GlobalTheory.T.conj_mem_bounded_adeles
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:25:08.537409+00:00
-- url     : https://prove2.me/theorems/abaa3866-2fc8-54dd-9b85-b8d46bdb9b8a
-- title:
--   T: conj mem bounded adeles
-- statement:
--   The T construction uses the conj mem bounded adeles property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjMemBoundedAdelesStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjMemBoundedAdelesStatement.lean#L9-L10

import Mathlib
import Definitions.hex_81.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjMemBoundedAdeles
import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
import Definitions.hex_4f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjMemBoundedAdelesStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.conj_mem_bounded_adeles : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (ι : Type) (f : ι → AE F E), f ∈ Bdd F E ι → (fun t => cA σ (f t)) ∈ Bdd F E ι := by sorry
