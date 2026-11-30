-- Prove2me | Theorems.hex_a8.hex_b3.Thm_GlobalTheory_LevNorm_PlaceSys_e_mul_eq_iff
-- name    : GlobalTheory.LevNorm.PlaceSys.e_mul_eq_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T19:35:03.124921+00:00
-- url     : https://prove2.me/theorems/a8b312b8-916f-42c0-8fea-f858c5acfe4c
-- title:
--   Place Sys: e mul eq iff
-- statement:
--   The Place Sys construction uses the e mul eq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsSingle.lean#L61-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsSingle.lean#L61-L65

import Mathlib
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_65.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG Formalism.L2.DIV
open GlobalTheory GlobalTheory.LevNorm
attribute [instance] PlaceSys.fK
open GlobalTheory.LevNorm.PlaceSys
variable {A : Type} [CommRing A] {S : Subring A} {P : Type} {k : P → Type} [∀ Q, Field (k Q)] {r : ∀ Q, S →+* k Q}
  (Z : PlaceSys A S P k r)

theorem GlobalTheory.LevNorm.PlaceSys.e_mul_eq_iff (Q : P) (a b : A) : Z.e Q * a = Z.e Q * b ↔ Z.p Q a = Z.p Q b := by sorry
