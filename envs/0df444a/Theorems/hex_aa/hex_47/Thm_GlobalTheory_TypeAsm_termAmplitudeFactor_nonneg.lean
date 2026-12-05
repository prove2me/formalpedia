-- Prove2me | Theorems.hex_aa.hex_47.Thm_GlobalTheory_TypeAsm_termAmplitudeFactor_nonneg
-- name    : GlobalTheory.TypeAsm.termAmplitudeFactor_nonneg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:50:07.74449+00:00
-- url     : https://prove2.me/theorems/aa4767bb-c2fd-519e-826f-cbb27178bdb5
-- title:
--   Type Asm: term Amplitude Factor nonneg
-- statement:
--   The Type Asm construction uses the term Amplitude Factor nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TermAmplitudeFactorNonneg.lean#L12-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TermAmplitudeFactorNonneg.lean#L12-L20

import Mathlib
import Definitions.hex_8e.hex_98.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PerRowC
import Definitions.hex_e7.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermAmplitudeFactorNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.KappaEndpoints
open GlobalTheory GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.TypeAsm.termAmplitudeFactor_nonneg {D : D7} (large₂ : SizeData₂ D) (CH Cs C : ℝ) (hC : 0 ≤ C) (j : ℕ) (δ : ℕ → D.host.E) :
    0 ≤ k2a large₂ CH Cs C j δ := by sorry
