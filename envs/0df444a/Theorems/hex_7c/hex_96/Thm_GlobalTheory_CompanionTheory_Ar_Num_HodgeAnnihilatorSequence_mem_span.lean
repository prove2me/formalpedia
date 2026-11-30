-- Prove2me | Theorems.hex_7c.hex_96.Thm_GlobalTheory_CompanionTheory_Ar_Num_HodgeAnnihilatorSequence_mem_span
-- name    : GlobalTheory.CompanionTheory.Ar.Num.HodgeAnnihilatorSequence.mem_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:55:46.965194+00:00
-- url     : https://prove2.me/theorems/7c96b1f4-c6ed-5270-a3e5-9d979aaa62f9
-- title:
--   Hodge Annihilator Sequence: mem span
-- statement:
--   The Hodge Annihilator Sequence construction uses the mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/HodgeImageLattice.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/HodgeImageLattice.lean#L13-L15

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_65.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeTestPointMembershipStatement
import Definitions.hex_f8.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeImageBaseChangeStatement
import Definitions.hex_a0.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeSecondGoodnessStatement
import Definitions.hex_35.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeAnnihilatorLatticeHoldsStatement
import Definitions.hex_b8.hex_40.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeImageLattice
import Theorems.hex_91.hex_88.Thm_PositivityTheory_Xgn_A_graph_restrict_bc_mem_span
import Theorems.hex_6b.hex_c7.Thm_PositivityTheory_Xgn_KernelLatticeBaseChange_mem_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.HodgeAnnihilatorSequence
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]

theorem GlobalTheory.CompanionTheory.Ar.Num.HodgeAnnihilatorSequence.mem_span {E : Type} [AddCommGroup E] [Module Ω E] (R : Subalgebra o Ω) {S : Set E} {e : E}
    (h : e ∈ S) : e ∈ spanOver R S := by sorry
