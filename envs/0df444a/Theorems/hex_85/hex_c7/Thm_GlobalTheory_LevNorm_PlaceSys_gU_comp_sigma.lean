-- Prove2me | Theorems.hex_85.hex_c7.Thm_GlobalTheory_LevNorm_PlaceSys_gU_comp_sigma
-- name    : GlobalTheory.LevNorm.PlaceSys.gU_comp_sigma
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T21:38:43.121935+00:00
-- url     : https://prove2.me/theorems/85c70260-c11e-4948-82c2-28cce816b3bd
-- title:
--   Place Sys: g U comp sigma
-- statement:
--   The Place Sys construction uses the g U comp sigma property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnitaryScalarMulIntegralLocalToGlobal.lean#L170-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnitaryScalarMulIntegralLocalToGlobal.lean#L170-L175

import Mathlib
import Definitions.hex_65.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingle
import Definitions.hex_48.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryScalarMulIntegralLocalToGlobal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.UG Formalism.L2.DIV GlobalTheory.LevNorm
noncomputable section
open GlobalTheory GlobalTheory.LevNorm GlobalTheory.LevNorm.PlaceSys
variable {A : Type} [CommRing A] {S : Subring A} {P : Type} {k : P → Type} [∀ Q, Field (k Q)] {r : ∀ Q, S →+* k Q}
  (Z : PlaceSys A S P k r) {σ : A →+* A}

theorem GlobalTheory.LevNorm.PlaceSys.gU_comp_sigma (hσ : ∀ a, σ (σ a) = a) (hS : ∀ a ∈ S, σ a ∈ S) (Q : P) :
    ∃ R, σ (Z.e R) = Z.e Q ∧ ∃ t : Z.K R →+* Z.K Q, ∀ a, t (Z.p R a) = Z.p Q (σ a) := by sorry
