-- Prove2me | Theorems.hex_a6.hex_8d.Thm_GlobalTheory_CompactDualOmega_exists_isOmegaLeb
-- name    : GlobalTheory.CompactDualOmega.exists_isOmegaLeb
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:50:49.29493+00:00
-- url     : https://prove2.me/theorems/a68d8fb5-3a1b-5208-84f1-7d74fc6417f3
-- title:
--   Compact Dual Omega: exists is Omega Leb
-- statement:
--   The Compact Dual Omega construction uses the exists is Omega Leb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ReImMapSurjective.lean#L90-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ReImMapSurjective.lean#L90-L115

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_ae.hex_59.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqEqOfOmegaDensity
import Definitions.hex_56.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ReImMapSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions MeasureTheory Filter Topology Matrix
open scoped NNReal
noncomputable section
open GlobalTheory GlobalTheory.CompactDualOmega

theorem GlobalTheory.CompactDualOmega.exists_isOmegaLeb : ∀ P Q : ℕ, ∃ lam : Measure (lieU P Q), IsOmegaLeb lam := by sorry
