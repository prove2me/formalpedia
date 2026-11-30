-- Prove2me | Theorems.hex_c1.hex_7f.Thm_GlobalTheory_HTRho_mem_homO
-- name    : GlobalTheory.HTRho.mem_homO
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:22:22.030334+00:00
-- url     : https://prove2.me/theorems/c17f89c2-3066-4827-8ad5-556521b4423f
-- title:
--   HTRho: mem hom O
-- statement:
--   The HTRho construction uses the mem hom O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QActMSubAlgebraMap.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QActMSubAlgebraMap.lean#L23-L27

import Mathlib
import Definitions.hex_b1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QActMSubAlgebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HTRho
variable {k H O C : Type*} [Field k] [AddCommGroup H] [Module k H] [Ring O] [CommRing C] [Algebra C O]

theorem GlobalTheory.HTRho.mem_homO {X Y : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (σX : O →+* Module.End k X) (σY : O →+* Module.End k Y) (T : X →ₗ[k] Y) :
    T ∈ homO σX σY ↔ ∀ a x, T (σX a x) = σY a (T x) := by sorry
