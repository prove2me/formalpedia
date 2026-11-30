-- Prove2me | Theorems.hex_c7.hex_b0.Thm_GlobalTheory_SSRank_exists_summand
-- name    : GlobalTheory.SSRank.exists_summand
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T22:36:23.251457+00:00
-- url     : https://prove2.me/theorems/c7b08614-976a-5439-98b5-1f1f210e544a
-- title:
--   SSRank: exists summand
-- statement:
--   The SSRank construction uses the exists summand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AbsIrreducibleConstituentRanksUniqueOfCharpoly.lean#L202-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AbsIrreducibleConstituentRanksUniqueOfCharpoly.lean#L202-L234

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

theorem GlobalTheory.SSRank.exists_summand (p : Σ m : ℕ, Γ →* GL (Fin m) K) (hp : IsIrrSub p.2 ⊤) :
    ∀ (L' : List (Σ m : ℕ, Γ →* GL (Fin m) K)) (F : (Fin p.1 → K) →ₗ[K] (sumRep L').V),
      Function.Injective F → (∀ g v, F (glRep p.2 g v) = (sumRep L').ρ g (F v)) →
      ∃ q ∈ L', ∃ φ : (Fin p.1 → K) →ₗ[K] (Fin q.1 → K), Function.Injective φ ∧
        ∀ g v, φ (glRep p.2 g v) = glRep q.2 g (φ v) := by sorry
