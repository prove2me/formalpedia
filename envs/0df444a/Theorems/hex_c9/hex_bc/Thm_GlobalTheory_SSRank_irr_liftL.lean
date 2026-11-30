-- Prove2me | Theorems.hex_c9.hex_bc.Thm_GlobalTheory_SSRank_irr_liftL
-- name    : GlobalTheory.SSRank.irr_liftL
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T04:17:17.258137+00:00
-- url     : https://prove2.me/theorems/c9bcf73a-7dc1-4bc0-a8b2-d57cbb2bebf0
-- title:
--   SSRank: irr lift L
-- statement:
--   The SSRank construction uses the irr lift L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AbsIrreducibleConstituentRanksUniqueOfCharpoly.lean#L357-L367
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AbsIrreducibleConstituentRanksUniqueOfCharpoly.lean#L357-L367

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_5c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsIrreducibleConstituentRanksUniqueOfCharpoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SSRank
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial
attribute [instance] FRep.acg FRep.mod FRep.fd
variable {k : Type} [Field k] {Γ : Type} [Group Γ]

theorem GlobalTheory.SSRank.irr_liftL (L : List (Σ m : ℕ, Γ →* GL (Fin m) k)) (hL : ∀ p ∈ L, 1 ≤ p.1 ∧ AbsIrrSub p.2 ⊤) :
    ∀ p ∈ liftL L, 1 ≤ p.1 ∧ IsIrrSub p.2 ⊤ := by sorry
