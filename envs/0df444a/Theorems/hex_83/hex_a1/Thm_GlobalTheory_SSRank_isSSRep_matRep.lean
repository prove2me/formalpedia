-- Prove2me | Theorems.hex_83.hex_a1.Thm_GlobalTheory_SSRank_isSSRep_matRep
-- name    : GlobalTheory.SSRank.isSSRep_matRep
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T04:16:56.360221+00:00
-- url     : https://prove2.me/theorems/83a11742-e565-40ad-ae10-404ea76d8643
-- title:
--   SSRank: is SSRep mat Rep
-- statement:
--   The SSRank construction uses the is SSRep mat Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AbsIrreducibleConstituentRanksUniqueOfCharpoly.lean#L44-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AbsIrreducibleConstituentRanksUniqueOfCharpoly.lean#L44-L68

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

theorem GlobalTheory.SSRank.isSSRep_matRep {n : ℕ} (b : Module.Basis (Fin n) K V) (ρ : Representation K Γ V)
    (h : ρ.IsSemisimpleRepresentation) : IsSSRep (matRep b ρ) := by sorry
