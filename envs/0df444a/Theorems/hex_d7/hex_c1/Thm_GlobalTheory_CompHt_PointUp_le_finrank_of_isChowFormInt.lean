-- Prove2me | Theorems.hex_d7.hex_c1.Thm_GlobalTheory_CompHt_PointUp_le_finrank_of_isChowFormInt
-- name    : GlobalTheory.CompHt.PointUp.le_finrank_of_isChowFormInt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:39:29.693349+00:00
-- url     : https://prove2.me/theorems/d7c1d262-7992-5866-80cf-c382768f62a2
-- title:
--   Point Up: le finrank of is Chow Form Int
-- statement:
--   The Point Up construction uses the le finrank of is Chow Form Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChowFormDegreeLeFieldDegreeAlgebraicPoint.lean#L208-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChowFormDegreeLeFieldDegreeAlgebraicPoint.lean#L208-L263

import Mathlib
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_a3.hex_30.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsAlgebraicIndependentGenericPoint
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjPointIdealMemProjComponentsOfIsProjPureDim
import Definitions.hex_b8.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFormDegreeLeHilbertDegreeEvalNeZero
import Definitions.hex_9a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChowFormDegreeLeFieldDegreeAlgebraicPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.ChowHt GlobalTheory.CompHt
open GlobalTheory GlobalTheory.CompHt GlobalTheory.CompHt.PointUp
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {N : ℕ}
set_option autoImplicit false
open MvPolynomial
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {N : ℕ}

theorem GlobalTheory.CompHt.PointUp.le_finrank_of_isChowFormInt : ∀ (K : Type) [Field K] (N δ : ℕ) (y : Fin N → AlgebraicClosure K)
    (j : Fin N) (f : MvPolynomial (Fin (0 + 1) × Fin N) K), y j = 1 → _root_.GlobalTheory.ChowHt.IsChowFormInt (_root_.GlobalTheory.CompHt.coneIdeal K y) 0 δ f →
    δ ≤ Module.finrank K (IntermediateField.adjoin K (Set.range y)) := by sorry
