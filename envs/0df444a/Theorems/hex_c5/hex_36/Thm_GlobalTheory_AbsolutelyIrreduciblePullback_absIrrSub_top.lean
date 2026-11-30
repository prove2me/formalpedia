-- Prove2me | Theorems.hex_c5.hex_36.Thm_GlobalTheory_AbsolutelyIrreduciblePullback_absIrrSub_top
-- name    : GlobalTheory.AbsolutelyIrreduciblePullback.absIrrSub_top
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T04:10:35.693858+00:00
-- url     : https://prove2.me/theorems/c5361a14-4252-4e8a-afc7-820ca800f8f4
-- title:
--   Absolutely Irreducible Pullback: abs Irr Sub top
-- statement:
--   The Absolutely Irreducible Pullback construction uses the abs Irr Sub top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsCompEq.lean#L53-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsCompEq.lean#L53-L88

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

theorem GlobalTheory.AbsolutelyIrreduciblePullback.absIrrSub_top {Γ : Type} [Group Γ] {K : Type} [Field K] [IsAlgClosed K] {n : ℕ}
    (hn : 1 ≤ n) (ρ : Γ →* GL (Fin n) K)
    (h : ∀ W : Submodule K (Fin n → K), IsInv ρ W → W = ⊥ ∨ W = ⊤) : AbsIrrSub ρ ⊤ := by sorry
