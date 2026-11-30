-- Prove2me | Theorems.hex_4a.hex_79.Thm_GlobalTheory_ConjTwist_revMat_mul_self
-- name    : GlobalTheory.ConjTwist.revMat_mul_self
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T03:57:00.939746+00:00
-- url     : https://prove2.me/theorems/4a79874f-9d69-426a-a784-c5feba723cf1
-- title:
--   Conj Twist: rev Mat mul self
-- statement:
--   The Conj Twist construction uses the rev Mat mul self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetTwistedConjugateIsKTypeOfReversed.lean#L89-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetTwistedConjugateIsKTypeOfReversed.lean#L89-L95

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_d3.hex_1d.Def_ReciprocityTheory_DualLattices_FischerSelfNeZero
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TotalDegreeSubstFLe
import Definitions.hex_81.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetTwistedConjugateIsKTypeOfReversed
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
open GlobalTheory GlobalTheory.ConjTwist
variable {k : ℕ}

theorem GlobalTheory.ConjTwist.revMat_mul_self : revMat k * revMat k = 1 := by sorry
