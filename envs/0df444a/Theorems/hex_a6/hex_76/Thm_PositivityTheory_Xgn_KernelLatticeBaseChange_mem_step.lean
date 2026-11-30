-- Prove2me | Theorems.hex_a6.hex_76.Thm_PositivityTheory_Xgn_KernelLatticeBaseChange_mem_step
-- name    : PositivityTheory.Xgn.KernelLatticeBaseChange.mem_step
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:57:18.81213+00:00
-- url     : https://prove2.me/theorems/a676aa19-51d8-59cc-9da6-36ab95de0203
-- title:
--   Kernel Lattice Base Change: mem step
-- statement:
--   The Kernel Lattice Base Change construction uses the mem step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/KernelLatticeBaseChange.lean#L177-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/KernelLatticeBaseChange.lean#L177-L208

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_3b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeFiniteProjectiveBaseChange
import Definitions.hex_57.hex_ec.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_KernelLatticeBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.KernelLatticeBaseChange
variable {Ω C : Type} [Field Ω] [Field C] [Algebra Ω C]
variable {F : Type} [Zero F] {n : ℕ}
variable {Sg : Type} {r s : Sg → ℕ}

theorem PositivityTheory.Xgn.KernelLatticeBaseChange.mem_step [One F] (D : LieLatticeData Ω F n Sg r s) (τ : Sg) {χ : F → Ω} (h1 : χ 1 = 1) (i : Fin n)
    (c : Ω) (m : Fin (r τ) → Ω) :
    (c, m) ∈ D.stepGraph τ χ i ↔
      ∃ g, (g, m) ∈ D.Th τ ∧ g ∈ charSub χ i ∧ g (Pi.single i 1) = c := by sorry
