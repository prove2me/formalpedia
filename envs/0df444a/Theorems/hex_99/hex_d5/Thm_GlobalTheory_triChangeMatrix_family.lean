-- Prove2me | Theorems.hex_99.hex_d5.Thm_GlobalTheory_triChangeMatrix_family
-- name    : GlobalTheory.triChangeMatrix_family
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:42:41.271797+00:00
-- url     : https://prove2.me/theorems/99d52280-8bd8-425f-aef8-cba75df5d7a1
-- title:
--   Global Theory: tri Change Matrix family
-- statement:
--   The Global Theory construction uses the tri Change Matrix family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramDetSnocTriangular.lean#L45-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramDetSnocTriangular.lean#L45-L54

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

theorem GlobalTheory.triChangeMatrix_family {i : ℕ} (e : Fin (i + 1) → V) (d : Fin i → K) (c : Fin (i + 1) → K) :
    (Fin.snoc (α := fun _ => V) (fun j => d j • e j.castSucc) (∑ k, c k • e k)) =
      fun j => ∑ k, triChangeMatrix d c k j • e k := by sorry
