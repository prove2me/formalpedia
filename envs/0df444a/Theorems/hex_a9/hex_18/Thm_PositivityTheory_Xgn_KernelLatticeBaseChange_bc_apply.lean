-- Prove2me | Theorems.hex_a9.hex_18.Thm_PositivityTheory_Xgn_KernelLatticeBaseChange_bc_apply
-- name    : PositivityTheory.Xgn.KernelLatticeBaseChange.bc_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:57:42.465501+00:00
-- url     : https://prove2.me/theorems/a9187ef4-a161-52fb-9487-09415581cab4
-- title:
--   Kernel Lattice Base Change: bc apply
-- statement:
--   The Kernel Lattice Base Change construction uses the bc apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/KernelLatticeBaseChange.lean#L65-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/KernelLatticeBaseChange.lean#L65-L65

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

theorem PositivityTheory.Xgn.KernelLatticeBaseChange.bc_apply {ι : Type} (x : ι → Ω) (j : ι) : bcMap Ω C ι x j = algebraMap Ω C (x j) := by sorry
