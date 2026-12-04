-- Prove2me | Theorems.hex_a5.hex_25.Thm_GlobalTheory_SSRank_bn_gen
-- name    : GlobalTheory.SSRank.bn_gen
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T21:46:58.349072+00:00
-- url     : https://prove2.me/theorems/a525f1a0-2dcd-4fe5-861e-62121707d4c3
-- title:
--   SSRank: bn gen
-- statement:
--   The SSRank construction uses the bn gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AbsIrreducibleConstituentRanksUniqueOfCharpoly.lean#L70-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AbsIrreducibleConstituentRanksUniqueOfCharpoly.lean#L70-L98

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
variable {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem GlobalTheory.SSRank.bn_gen {W : Type} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (ρ : Representation K Γ V) (σ : Representation K Γ W)
    (hρ : IsSemisimpleModule (MonoidAlgebra K Γ) ρ.asModule)
    (hσ : IsSemisimpleModule (MonoidAlgebra K Γ) σ.asModule)
    (hc : ∀ g, (ρ g).charpoly = (σ g).charpoly) :
    ∃ e : V ≃ₗ[K] W, ∀ g, (e : V →ₗ[K] W) ∘ₗ ρ g = σ g ∘ₗ (e : V →ₗ[K] W) := by sorry
