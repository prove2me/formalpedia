-- Prove2me | Theorems.hex_8f.hex_72.Thm_GlobalTheory_AbsolutelyIrreduciblePullback_isInv_pullSub
-- name    : GlobalTheory.AbsolutelyIrreduciblePullback.isInv_pullSub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T04:17:03.889799+00:00
-- url     : https://prove2.me/theorems/8f729362-235b-5720-b455-33d28a5f1356
-- title:
--   Absolutely Irreducible Pullback: is Inv pull Sub
-- statement:
--   The Absolutely Irreducible Pullback construction uses the is Inv pull Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsCompEq.lean#L41-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsCompEq.lean#L41-L51

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_96.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCompEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.AbsolutelyIrreduciblePullback
open Formalism.MainNotions.N

theorem GlobalTheory.AbsolutelyIrreduciblePullback.isInv_pullSub {Γ : Type} [Group Γ] {K L : Type} [Field K] [Field L] (f : K →+* L) {n : ℕ}
    (ρ : Γ →* GL (Fin n) K) (W : Submodule L (Fin n → L)) (hW : IsInv (mapRep f ρ) W) :
    IsInv ρ (pullSub f W) := by sorry
