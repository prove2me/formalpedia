-- Prove2me | Theorems.hex_b3.hex_54.Thm_GlobalTheory_CompanionTheory_FieldGen_algebraicIndependent_of_adjoin_eq
-- name    : GlobalTheory.CompanionTheory.FieldGen.algebraicIndependent_of_adjoin_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:19:19.024985+00:00
-- url     : https://prove2.me/theorems/b354598a-4083-4496-81d4-db757844d312
-- title:
--   Field Gen: algebraic Independent of adjoin eq
-- statement:
--   The Field Gen construction uses the algebraic Independent of adjoin eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AlgIndepOfSameAdjoin.lean#L49-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AlgIndepOfSameAdjoin.lean#L49-L65

import Mathlib
import Definitions.hex_1d.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AlgIndepOfSameAdjoin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FieldGen

theorem GlobalTheory.CompanionTheory.FieldGen.algebraicIndependent_of_adjoin_eq :
    ∀ (K L J : Type) [Field K] [Field L] [Algebra K L] [Finite J] (x y : J → L),
      AlgebraicIndependent K x →
      IntermediateField.adjoin K (Set.range x) = IntermediateField.adjoin K (Set.range y) →
      AlgebraicIndependent K y := by sorry
