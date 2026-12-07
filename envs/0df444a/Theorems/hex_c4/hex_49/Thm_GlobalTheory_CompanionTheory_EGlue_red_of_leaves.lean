-- Prove2me | Theorems.hex_c4.hex_49.Thm_GlobalTheory_CompanionTheory_EGlue_red_of_leaves
-- name    : GlobalTheory.CompanionTheory.EGlue.red_of_leaves
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:04:49.792033+00:00
-- url     : https://prove2.me/theorems/c449cf56-2092-5db9-b4e5-a73c13163720
-- title:
--   EGlue: red of leaves
-- statement:
--   The EGlue construction uses the red of leaves property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankPosOfLeaves.lean#L67-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankPosOfLeaves.lean#L67-L72

import Mathlib
import Definitions.hex_01.hex_42.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TreeParts
import Definitions.hex_e0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankPosOfLeaves
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EGlue
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {a b : ℕ}

theorem GlobalTheory.CompanionTheory.EGlue.red_of_leaves {Q : ∀ M : ℕ, Submodule ℂ (Sm E M) → Prop} : ∀ {N : ℕ} {t : Tr E N},
    t.AllLeaves (fun M V => 0 < M ∧ Q M V) → Red t := by sorry
