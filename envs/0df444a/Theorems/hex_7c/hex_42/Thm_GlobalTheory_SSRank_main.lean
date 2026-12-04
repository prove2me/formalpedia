-- Prove2me | Theorems.hex_7c.hex_42.Thm_GlobalTheory_SSRank_main
-- name    : GlobalTheory.SSRank.main
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T21:28:50.986336+00:00
-- url     : https://prove2.me/theorems/7c420c0b-09d3-5d79-8747-8ba7e0a9c918
-- title:
--   SSRank: main
-- statement:
--   The SSRank construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AbsIrreducibleConstituentRanksUniqueOfCharpoly.lean#L272-L322
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AbsIrreducibleConstituentRanksUniqueOfCharpoly.lean#L272-L322

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_5c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsIrreducibleConstituentRanksUniqueOfCharpoly
import Theorems.hex_36.hex_1c.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_main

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

theorem GlobalTheory.SSRank.main : ∀ (L L' : List (Σ m : ℕ, Γ →* GL (Fin m) K)),
    (∀ p ∈ L, 1 ≤ p.1 ∧ IsIrrSub p.2 ⊤) → (∀ p ∈ L', 1 ≤ p.1 ∧ IsIrrSub p.2 ⊤) →
    (∀ g, cpL L g = cpL L' g) → (L.map Sigma.fst).Perm (L'.map Sigma.fst)
  := by sorry
