-- Prove2me | Theorems.hex_8b.hex_2d.Thm_GlobalTheory_triChangeMatrix_det
-- name    : GlobalTheory.triChangeMatrix_det
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:42:38.719031+00:00
-- url     : https://prove2.me/theorems/8b2db9a3-a5dd-4e36-9fda-fcd0bd500c5f
-- title:
--   Global Theory: tri Change Matrix det
-- statement:
--   The Global Theory construction uses the tri Change Matrix det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramDetSnocTriangular.lean#L56-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramDetSnocTriangular.lean#L56-L67

import Mathlib
import Definitions.hex_60.hex_dd.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ConjSymm
import Definitions.hex_82.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramDetSnocTriangular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.GeometryOfNumbersTheory
open scoped Matrix
open GlobalTheory
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]

theorem GlobalTheory.triChangeMatrix_det {i : ℕ} (d : Fin i → K) (c : Fin (i + 1) → K) :
    (triChangeMatrix d c).det = (∏ j, d j) * c (Fin.last i) := by sorry
