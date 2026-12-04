-- Prove2me | Theorems.hex_56.hex_45.Thm_P2M_GlobalTheory_CompanionTheory_FamClP_mem_rStab__d57973e15c97
-- name    : P2M_GlobalTheory_CompanionTheory_FamClP_mem_rStab__d57973e15c97
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T19:07:23.194653+00:00
-- url     : https://prove2.me/theorems/56458ba9-ed73-5e14-9d2e-393df9afe54b
-- title:
--   P2 M Global Theory Companion Theory Fam Cl P mem r Stab  d57973e15c97: P2 M Global Theory Companion Theory Fam Cl P mem r Stab  d57973e15c97
-- statement:
--   The P2 M Global Theory Companion Theory Fam Cl P mem r Stab  d57973e15c97 construction uses the P2 M Global Theory Companion Theory Fam Cl P mem r Stab  d57973e15c97 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelFamInf.lean#L14-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelFamInf.lean#L14-L14

import Mathlib
import Definitions.hex_88.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FinConv
import Definitions.hex_4d.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelFamInf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.BCT PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.FC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FamClP
variable {H : Type} [Group H]

theorem P2M_GlobalTheory_CompanionTheory_FamClP_mem_rStab__d57973e15c97 {u : H → ℂ} {r : H} : r ∈ rStab u ↔ ∀ x, u (x * r) = u x := by sorry

alias «GlobalTheory».«CompanionTheory».«FamClP».«mem_rStab'» := P2M_GlobalTheory_CompanionTheory_FamClP_mem_rStab__d57973e15c97
