-- Prove2me | Theorems.hex_86.hex_b6.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_FiniteProjectionsGeneric_eval_rowsPoly_068165e19a30
-- name    : P2M_GroundTheory_Heights__Heights_ComplexSets_FiniteProjectionsGeneric_eval_rowsPoly_068165e19a30
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T00:50:25.004863+00:00
-- url     : https://prove2.me/theorems/86b6d3fd-96d4-42e9-aa50-11a62c35be6e
-- title:
--   P2 M Ground Theory Heights  Heights Complex Sets Finite Projections Generic eval rows Poly 068165e19a30: P2 M Ground Theory Heights  Heights Complex Sets Finite Projections Generic eval rows Poly 0681
-- statement:
--   The P2 M Ground Theory Heights  Heights Complex Sets Finite Projections Generic eval rows Poly 068165e19a30 construction uses the P2 M Ground Theory Heights  Heights Complex Sets Finite Projections Generic eval rows Poly 068165e19a30 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PFiniteProjectionsGeneric.lean#L19-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PFiniteProjectionsGeneric.lean#L19-L26

import Mathlib
import Definitions.hex_6e.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_Statements
import Definitions.hex_45.hex_73.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StFiniteProjectionsGeneric
import Definitions.hex_26.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StUnitaryZariskiDense
import Definitions.hex_f1.hex_dd.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFiniteProjectionsGeneric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ComplexSets GroundTheory.Heights₂.Heights.ComplexSets.FiniteProjectionsGeneric
open MvPolynomial Matrix
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_ComplexSets_FiniteProjectionsGeneric_eval_rowsPoly_068165e19a30 {n d : ℕ} (F : Matrix (Fin n) (Fin n) ℂ) (s : Fin d → Fin n)
    (p : MvPolynomial (Fin d × Fin n) ℂ) (U : Matrix (Fin n) (Fin n) ℂ) :
    eval (entries U) (rowsPoly F s p) = eval (entries ((F * U).submatrix s id)) p := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ComplexSets».«FiniteProjectionsGeneric».«eval_rowsPoly» := P2M_GroundTheory_Heights__Heights_ComplexSets_FiniteProjectionsGeneric_eval_rowsPoly_068165e19a30
