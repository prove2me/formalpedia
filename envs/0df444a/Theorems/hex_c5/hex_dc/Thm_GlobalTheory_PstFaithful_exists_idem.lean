-- Prove2me | Theorems.hex_c5.hex_dc.Thm_GlobalTheory_PstFaithful_exists_idem
-- name    : GlobalTheory.PstFaithful.exists_idem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:22:30.425953+00:00
-- url     : https://prove2.me/theorems/c5dc2a23-cc9c-54a8-a8d4-f3a22d6f4342
-- title:
--   Pst Faithful: exists idem
-- statement:
--   The Pst Faithful construction uses the exists idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqZeroOfWdMkPhiDPow.lean#L12-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqZeroOfWdMkPhiDPow.lean#L12-L58

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_06.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResEqIff
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_49.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfWdMkPhiDPow
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial TensorProduct Module GlobalTheory.Pst
open GlobalTheory GlobalTheory.PstFaithful

theorem GlobalTheory.PstFaithful.exists_idem {LL U D R : Type} [Field LL] [Field U] [AddCommGroup D] [Module LL D]
    (m : U →+* End LL D) (F : Type) [Field F] [Algebra LL F] (τ : U →+* F)
    [CommRing R] [IsSemisimpleRing R] (α : R →+* End LL D) (π : R →+* F) (iL : LL → R) (iU : U → R)
    (h1 : ∀ a, α (iL a) = algebraMap LL (End LL D) a) (h2 : ∀ c, α (iU c) = m c)
    (h3 : ∀ a, π (iL a) = algebraMap LL F a) (h4 : ∀ c, π (iU c) = τ c) :
    ∃ e : R, π e = 1 ∧ ∀ x, letterMk m F τ x = 0 → α e x = 0 := by sorry
