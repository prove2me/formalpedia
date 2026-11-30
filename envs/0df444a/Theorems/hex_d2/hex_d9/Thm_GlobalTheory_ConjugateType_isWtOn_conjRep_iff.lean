-- Prove2me | Theorems.hex_d2.hex_d9.Thm_GlobalTheory_ConjugateType_isWtOn_conjRep_iff
-- name    : GlobalTheory.ConjugateType.isWtOn_conjRep_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T03:58:15.464151+00:00
-- url     : https://prove2.me/theorems/d2d98b44-d987-4600-af41-ca3447b3b0ce
-- title:
--   Conjugate Type: is Wt On conj Rep iff
-- statement:
--   The Conjugate Type construction uses the is Wt On conj Rep iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsConjugateUnitaryKTypeSameWeight.lean#L122-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsConjugateUnitaryKTypeSameWeight.lean#L122-L140

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_d3.hex_1d.Def_ReciprocityTheory_DualLattices_FischerSelfNeZero
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TotalDegreeSubstFLe
import Definitions.hex_37.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjugateUnitaryKTypeSameWeight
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
open GlobalTheory GlobalTheory.ConjugateType
variable {k : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem GlobalTheory.ConjugateType.isWtOn_conjRep_iff (ε : Fin k → Bool) (σ : Matrix (Fin k) (Fin k) ℂ → (H →L[ℂ] H)) (μ : Fin k → ℝ)
    (v : ConjSp H) :
    IsWtOn (Formalism.REAL.Kset ε) (conjRep σ) μ v ↔ IsWtOn (Formalism.REAL.Kset ε) σ μ (ConjSp.out v) := by sorry
