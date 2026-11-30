-- Prove2me | Theorems.hex_76.hex_37.Thm_GlobalTheory_SSRank_ss_sumRep
-- name    : GlobalTheory.SSRank.ss_sumRep
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T22:19:51.002288+00:00
-- url     : https://prove2.me/theorems/76378a5e-6f35-569e-b9ce-06502dc72b47
-- title:
--   SSRank: ss sum Rep
-- statement:
--   The SSRank construction uses the ss sum Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AbsIrreducibleConstituentRanksUniqueOfCharpoly.lean#L190-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AbsIrreducibleConstituentRanksUniqueOfCharpoly.lean#L190-L200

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
variable {K : Type} [Field K] {Γ : Type} [Group Γ]

theorem GlobalTheory.SSRank.ss_sumRep : ∀ (L : List (Σ m : ℕ, Γ →* GL (Fin m) K)), (∀ p ∈ L, IsIrrSub p.2 ⊤) →
    IsSemisimpleModule (MonoidAlgebra K Γ) (sumRep L).ρ.asModule
  := by sorry
