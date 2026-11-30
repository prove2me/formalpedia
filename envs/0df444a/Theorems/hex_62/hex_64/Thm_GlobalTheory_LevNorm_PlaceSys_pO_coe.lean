-- Prove2me | Theorems.hex_62.hex_64.Thm_GlobalTheory_LevNorm_PlaceSys_pO_coe
-- name    : GlobalTheory.LevNorm.PlaceSys.pO_coe
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T21:25:38.663101+00:00
-- url     : https://prove2.me/theorems/6264a851-c5e9-5103-8536-77fd01194d14
-- title:
--   Place Sys: p O coe
-- statement:
--   The Place Sys construction uses the p O coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsSingle.lean#L90-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsSingle.lean#L90-L90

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

theorem GlobalTheory.LevNorm.PlaceSys.pO_coe (Q : P) (s : S) : (Z.pO Q s : Z.K Q) = Z.p Q s := by sorry
