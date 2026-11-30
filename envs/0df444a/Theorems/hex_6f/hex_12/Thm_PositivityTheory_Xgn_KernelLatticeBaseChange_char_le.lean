-- Prove2me | Theorems.hex_6f.hex_12.Thm_PositivityTheory_Xgn_KernelLatticeBaseChange_char_le
-- name    : PositivityTheory.Xgn.KernelLatticeBaseChange.char_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:57:13.968189+00:00
-- url     : https://prove2.me/theorems/6f12c7f6-d7f9-5ca0-8c2e-72f1d4476a9d
-- title:
--   Kernel Lattice Base Change: char le
-- statement:
--   The Kernel Lattice Base Change construction uses the char le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/KernelLatticeBaseChange.lean#L147-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/KernelLatticeBaseChange.lean#L147-L153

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

theorem PositivityTheory.Xgn.KernelLatticeBaseChange.char_le [Fintype F] (χ : F → Ω) (i : Fin n) :
    charSub (fun a => algebraMap Ω C (χ a)) i ≤ Submodule.span C (bcMap Ω C _ '' charSub χ i) := by sorry
