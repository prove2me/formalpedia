-- Prove2me | Theorems.hex_82.hex_4b.Thm_P2M_GlobalTheory_GLm_Stages_sum_fibres__c3d7ef34ab5d
-- name    : P2M_GlobalTheory_GLm_Stages_sum_fibres__c3d7ef34ab5d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:12:59.861312+00:00
-- url     : https://prove2.me/theorems/824ba959-13b8-4816-b0aa-883cb80b5b6a
-- title:
--   P2 M Global Theory GLm Stages sum fibres  c3d7ef34ab5d: P2 M Global Theory GLm Stages sum fibres  c3d7ef34ab5d
-- statement:
--   The P2 M Global Theory GLm Stages sum fibres  c3d7ef34ab5d construction uses the P2 M Global Theory GLm Stages sum fibres  c3d7ef34ab5d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MirabolicInductionPhiPlusInductionFromBlockUni.lean#L22-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MirabolicInductionPhiPlusInductionFromBlockUni.lean#L22-L31

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_fd.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MirabolicInductionPhiPlusInductionFromBlockUni
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.Stages
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical

theorem P2M_GlobalTheory_GLm_Stages_sum_fibres__c3d7ef34ab5d {G G' : Type} [Group G] [Group G'] [Fintype G] [Fintype G'] (P : Subgroup G) (π : G → G')
    (hmul : ∀ a ∈ P, ∀ b ∈ P, π (a * b) = π a * π b) (hs : ∀ y, ∃ p ∈ P, π p = y) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ h : G' → ℂ, (∑ p, if p ∈ P then h (π p) else 0) = (N : ℂ) * ∑ y, h y := by sorry

alias «GlobalTheory».«GLm».«Stages».«sum_fibres'» := P2M_GlobalTheory_GLm_Stages_sum_fibres__c3d7ef34ab5d
