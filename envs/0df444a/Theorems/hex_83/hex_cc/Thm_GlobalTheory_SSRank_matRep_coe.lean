-- Prove2me | Theorems.hex_83.hex_cc.Thm_GlobalTheory_SSRank_matRep_coe
-- name    : GlobalTheory.SSRank.matRep_coe
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T22:18:45.781722+00:00
-- url     : https://prove2.me/theorems/83cc6fd1-688a-490d-9ceb-93ab523e2675
-- title:
--   SSRank: mat Rep coe
-- statement:
--   The SSRank construction uses the mat Rep coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AbsIrreducibleConstituentRanksUniqueOfCharpoly.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AbsIrreducibleConstituentRanksUniqueOfCharpoly.lean#L30-L33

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

theorem GlobalTheory.SSRank.matRep_coe {n : ℕ} (b : Module.Basis (Fin n) K V) (ρ : Representation K Γ V) (g : Γ) :
    ((matRep b ρ g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = LinearMap.toMatrix b b (ρ g) := by sorry
