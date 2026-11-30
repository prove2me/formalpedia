-- Prove2me | Theorems.hex_5e.hex_d0.Thm_GlobalTheory_CapelliWeyl_map_det_eq
-- name    : GlobalTheory.CapelliWeyl.map_det_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:02:02.342095+00:00
-- url     : https://prove2.me/theorems/5ed03e4a-0876-4a88-926f-fbcab01c236b
-- title:
--   Capelli Weyl: map det eq
-- statement:
--   The Capelli Weyl construction uses the map det eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SumPermOfNotInjective.lean#L20-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SumPermOfNotInjective.lean#L20-L27

import Mathlib
import Definitions.hex_4b.hex_f1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HookLengthBound_CapelliMain
import Definitions.hex_c9.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumPermOfNotInjective
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial MeasureTheory
open GlobalTheory GlobalTheory.CapelliWeyl

theorem GlobalTheory.CapelliWeyl.map_det_eq {C W : Type} [CommRing C] [Ring W] {n : ℕ} (f : C →+* W)
    (M : Matrix (Fin n) (Fin n) C) :
    f M.det = ∑ p : Equiv.Perm (Fin n), ((Equiv.Perm.sign p : ℤˣ) : ℤ) •
      (List.ofFn fun j : Fin n => f (M (p j) j)).prod := by sorry
