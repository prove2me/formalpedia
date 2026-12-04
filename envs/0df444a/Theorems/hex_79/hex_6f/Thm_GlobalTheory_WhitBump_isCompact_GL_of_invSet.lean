-- Prove2me | Theorems.hex_79.hex_6f.Thm_GlobalTheory_WhitBump_isCompact_GL_of_invSet
-- name    : GlobalTheory.WhitBump.isCompact_GL_of_invSet
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:59:48.438985+00:00
-- url     : https://prove2.me/theorems/796f00bd-4b22-58bf-a185-84277ff9affe
-- title:
--   Whit Bump: is Compact GL of inv Set
-- statement:
--   The Whit Bump construction uses the is Compact GL of inv Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCompactGLOfCompactInvertibleMatrices.lean#L10-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCompactGLOfCompactInvertibleMatrices.lean#L10-L29

import Mathlib
import Definitions.hex_ee.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperDiagEqSdM
import Definitions.hex_5d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermAutomorphicFormIntegral
import Definitions.hex_bd.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactGLOfCompactInvertibleMatrices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep Matrix MeasureTheory GlobalTheory.WhitBump
open scoped ContDiff
open GlobalTheory GlobalTheory.WhitBump

theorem GlobalTheory.WhitBump.isCompact_GL_of_invSet : ∀ (E : Type) [Field E] [NumberField E] (n : ℕ) (T : Set (Lie E n)),
    IsCompact T → T ⊆ invSet E n →
      IsCompact {y : GL (Fin n) (Cinf E) | toL (y : Matrix (Fin n) (Fin n) (Cinf E)) ∈ T} := by sorry
