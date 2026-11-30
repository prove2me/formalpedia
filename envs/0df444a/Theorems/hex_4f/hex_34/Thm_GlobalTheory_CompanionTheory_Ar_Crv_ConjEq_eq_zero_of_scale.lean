-- Prove2me | Theorems.hex_4f.hex_34.Thm_GlobalTheory_CompanionTheory_Ar_Crv_ConjEq_eq_zero_of_scale
-- name    : GlobalTheory.CompanionTheory.Ar.Crv.ConjEq.eq_zero_of_scale
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:58:40.098132+00:00
-- url     : https://prove2.me/theorems/4f344cba-3973-5578-924c-28413e7cc346
-- title:
--   Conj Eq: eq zero of scale
-- statement:
--   The Conj Eq construction uses the eq zero of scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ConjugateEigenSubDegreeEq.lean#L15-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ConjugateEigenSubDegreeEq.lean#L15-L28

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_08.hex_4a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GapCondExample
import Definitions.hex_96.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ShortExactFirstTermBundle
import Definitions.hex_da.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LinearIndependentMapVec
import Definitions.hex_29.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsSplitInjectiveAndExists
import Definitions.hex_a1.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ShortExactEigenSubDegreeStatement
import Definitions.hex_05.hex_64.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigenspaceFrobeniusTwistStatement
import Definitions.hex_5f.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualEigenSubDegreeTransposeStatement
import Definitions.hex_e6.hex_22.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ConjugateEigenSubDegreeEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Crv
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Crv.ConjEq

theorem GlobalTheory.CompanionTheory.Ar.Crv.ConjEq.eq_zero_of_scale {S : Type} [Finite S] (h : S → ℤ) (p : ℕ) (hp : 2 ≤ p)
    (H : ∀ s, ∃ u, h u = p * h s) (s : S) : h s = 0 := by sorry
