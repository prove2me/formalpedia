-- Prove2me | Theorems.hex_51.hex_f4.Thm_GlobalTheory_CharpolyIso_nonempty_linear_equiv_of_charpoly_eq
-- name    : GlobalTheory.CharpolyIso.nonempty_linear_equiv_of_charpoly_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:09:25.395843+00:00
-- url     : https://prove2.me/theorems/51f4ae23-dd59-482f-beb9-82a418cb5248
-- title:
--   Charpoly Iso: nonempty linear equiv of charpoly eq
-- statement:
--   The Charpoly Iso construction uses the nonempty linear equiv of charpoly eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BrauerNesbittExistsEquivOfCharpolyEqHypotheses.lean#L99-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BrauerNesbittExistsEquivOfCharpolyEqHypotheses.lean#L99-L134

import Mathlib
import Definitions.hex_e6.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyLinearEquivOfCharpolyEq
import Definitions.hex_f4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BrauerNesbittExistsEquivOfCharpolyEqHypotheses
import Theorems.hex_99.hex_f7.Thm_GlobalTheory_TraceIso_nonempty_linear_equiv_of_charpoly_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CharpolyIso
open Module Polynomial GlobalTheory.TraceIso
variable {k A : Type} [Field k] [Ring A] [Algebra k A]

theorem GlobalTheory.CharpolyIso.nonempty_linear_equiv_of_charpoly_eq (n : ℕ) : ∀ (V W : Type) [AddCommGroup V] [Module k V] [Module A V]
    [IsScalarTower k A V] [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
    [FiniteDimensional k V] [FiniteDimensional k W] [IsSemisimpleModule A V] [IsSemisimpleModule A W],
    finrank k V + finrank k W ≤ n → (∀ a : A, cp k V a = cp k W a) → Nonempty (V ≃ₗ[A] W) := by sorry
