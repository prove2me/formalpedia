-- Prove2me | Theorems.hex_bf.hex_a6.Thm_GlobalTheory_T_locally_free_summand_criterion
-- name    : GlobalTheory.T.locally_free_summand_criterion
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:47:21.872016+00:00
-- url     : https://prove2.me/theorems/bfa6111b-02f0-5578-b8c5-fa9647a8fde4
-- title:
--   T: locally free summand criterion
-- statement:
--   The T construction uses the locally free summand criterion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/LocallyFreeSummandCriterionStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/LocallyFreeSummandCriterionStatement.lean#L6-L7

import Mathlib
import Definitions.hex_19.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeSummandCriterion
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_cb.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeSummandCriterionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.locally_free_summand_criterion : ∀ {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (R : Subalgebra o Ω) {V : Type} [AddCommGroup V] [Module Ω V] (U : Submodule Ω V) (N m : ℕ) (L : AddSubgroup V), LocFree R N L → (LocFree R m (L.map U.mkQ.toAddMonoidHom) → Summand L U) ∧ (Summand L U → LocFree R (Module.finrank Ω U) (L.comap U.subtype.toAddMonoidHom) ∧ LocFree R (N - Module.finrank Ω U) (L.map U.mkQ.toAddMonoidHom)) := by sorry
