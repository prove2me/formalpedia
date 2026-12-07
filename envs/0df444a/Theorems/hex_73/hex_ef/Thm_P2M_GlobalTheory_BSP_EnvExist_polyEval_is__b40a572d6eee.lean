-- Prove2me | Theorems.hex_73.hex_ef.Thm_P2M_GlobalTheory_BSP_EnvExist_polyEval_is__b40a572d6eee
-- name    : P2M_GlobalTheory_BSP_EnvExist_polyEval_is__b40a572d6eee
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:24:47.59494+00:00
-- url     : https://prove2.me/theorems/73ef2b79-1bf3-5037-bca4-8cc01c0bbc2a
-- title:
--   P2 M Global Theory BSP Env Exist poly Eval is  b40a572d6eee: P2 M Global Theory BSP Env Exist poly Eval is  b40a572d6eee
-- statement:
--   The P2 M Global Theory BSP Env Exist poly Eval is  b40a572d6eee construction uses the P2 M Global Theory BSP Env Exist poly Eval is  b40a572d6eee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EnvRingExists.lean#L27-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EnvRingExists.lean#L27-L42

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_6f.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDeltaRingStructureAdicCompletionStatement
import Definitions.hex_60.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDeltaRingHomOfDenseDeltaCommuteLocusStatement
import Definitions.hex_a6.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsAdicCompletionMapOfFgStatement
import Definitions.hex_58.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRingHomExtendIsAdicCompletionMapStatement
import Definitions.hex_80.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDeltaRingStructureQuotientSpanStatement
import Definitions.hex_fc.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DigitMonomialsBasisEnvelopeModPowStatement
import Definitions.hex_75.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrismaticEnvelopeRelationTriangularStatement
import Definitions.hex_b2.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAdicTopologicalBasisOfLevelBasesStatement
import Definitions.hex_c5.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EnvRingExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.EnvExist
variable {l : ℕ}

theorem P2M_GlobalTheory_BSP_EnvExist_polyEval_is__b40a572d6eee [Fact l.Prime] {A C : Type} [CommRing A] [CommRing C] (D : Delta l A) (DC : Delta l C)
    (f : A →+* C) (hf : IsδMap D DC f) (v : C) :
    IsδMap (polyDelta D) DC (MvPolynomial.eval₂Hom f fun k => DC.δ^[k] v) := by sorry

alias «GlobalTheory».«BSP».«EnvExist».«polyEval_isδ» := P2M_GlobalTheory_BSP_EnvExist_polyEval_is__b40a572d6eee
