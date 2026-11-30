-- Prove2me | Theorems.hex_cd.hex_25.Thm_PositivityTheory_Xgn_KernelLatticeBaseChange_bc_van
-- name    : PositivityTheory.Xgn.KernelLatticeBaseChange.bc_van
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:57:13.537618+00:00
-- url     : https://prove2.me/theorems/cd25c7fd-f026-510f-bae2-7cb7177d43a2
-- title:
--   Kernel Lattice Base Change: bc van
-- statement:
--   The Kernel Lattice Base Change construction uses the bc van property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/KernelLatticeBaseChange.lean#L155-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/KernelLatticeBaseChange.lean#L155-L157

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

theorem PositivityTheory.Xgn.KernelLatticeBaseChange.bc_van {i : ℕ} {g : (Fin n → F) → Ω} (hg : g ∈ vanSub Ω F n i) :
    bcMap Ω C _ g ∈ vanSub C F n i := by sorry
