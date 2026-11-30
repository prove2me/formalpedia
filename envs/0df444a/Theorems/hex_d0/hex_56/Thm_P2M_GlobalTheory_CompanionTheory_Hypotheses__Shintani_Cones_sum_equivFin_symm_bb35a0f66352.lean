-- Prove2me | Theorems.hex_d0.hex_56.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_sum_equivFin_symm_bb35a0f66352
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_sum_equivFin_symm_bb35a0f66352
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:08:57.708368+00:00
-- url     : https://prove2.me/theorems/d056a64d-5634-52bd-a921-c46bb6814abb
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Cones sum equiv Fin symm bb35a0f66352: P2 M Global Theory Companion Theory Hypotheses  Shintani Cones sum equiv Fin symm bb35a0f66352
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Cones sum equiv Fin symm bb35a0f66352 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Cones sum equiv Fin symm bb35a0f66352 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ShintaniConeDecomposition.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ShintaniConeDecomposition.lean#L14-L17

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_35.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CongSubgroup
import Definitions.hex_bb.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ShintaniConeDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Cones
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Cones

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_sum_equivFin_symm_bb35a0f66352 {F M : Type} [AddCommMonoid M] (s : Finset F) (f : F → M) :
    ∑ i : Fin s.card, f (s.equivFin.symm i : F) = ∑ y ∈ s, f y := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Cones».«sum_equivFin_symm» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_sum_equivFin_symm_bb35a0f66352
