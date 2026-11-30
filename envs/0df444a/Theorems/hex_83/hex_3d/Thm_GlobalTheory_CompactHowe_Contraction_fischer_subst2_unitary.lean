-- Prove2me | Theorems.hex_83.hex_3d.Thm_GlobalTheory_CompactHowe_Contraction_fischer_subst2_unitary
-- name    : GlobalTheory.CompactHowe.Contraction.fischer_subst2_unitary
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:49:23.307733+00:00
-- url     : https://prove2.me/theorems/833d8d31-32d9-5493-92e9-3fa99e192ed3
-- title:
--   Contraction: fischer subst2 unitary
-- statement:
--   The Contraction construction uses the fischer subst2 unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLocalHoweContractionCompactUnitary.lean#L103-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLocalHoweContractionCompactUnitary.lean#L103-L106

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_d3.hex_1d.Def_ReciprocityTheory_DualLattices_FischerSelfNeZero
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TotalDegreeSubstFLe
import Definitions.hex_e1.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetTwistedConjugateIsKTypeOfReversedStatement
import Definitions.hex_0e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjugateUnitaryKTypeSameWeightStatement
import Definitions.hex_d9.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTensorTypesIntertwinerMatrixPolynomialsStatement
import Definitions.hex_c4.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalHoweContractionCompactUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S Matrix GlobalTheory.CompactHowe
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompactHowe GlobalTheory.CompactHowe.Contraction
open MvPolynomial ReciprocityTheory.PGsh
variable {N n : ℕ}

theorem GlobalTheory.CompactHowe.Contraction.fischer_subst2_unitary {h : Matrix (Fin N) (Fin N) ℂ} {g : Matrix (Fin n) (Fin n) ℂ}
    (hh : h ∈ UJset (allPos N)) (hg : g ∈ UJset (allPos n)) (P Q : MvPolynomial (Fin N × Fin n) ℂ) :
    fischer (subst2 h g P) (subst2 h g Q) = fischer P Q := by sorry
