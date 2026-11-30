-- Prove2me | Theorems.hex_57.hex_80.Thm_GlobalTheory_QuotRightInv_ae_mem_of_quot
-- name    : GlobalTheory.QuotRightInv.ae_mem_of_quot
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T10:47:43.210909+00:00
-- url     : https://prove2.me/theorems/5780b37f-9aad-59c4-bb40-c28ad86ebd38
-- title:
--   Quot Right Inv: ae mem of quot
-- statement:
--   The Quot Right Inv construction uses the ae mem of quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/QuotientMeasureRightInvariant.lean#L46-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/QuotientMeasureRightInvariant.lean#L46-L90

import Mathlib
import Definitions.hex_75.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNormalisedCutoffStatement
import Definitions.hex_e5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuotientMeasureRightInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.QuotRightInv
open PI

theorem GlobalTheory.QuotRightInv.ae_mem_of_quot {m : ℕ} {G S : Set (Matrix (Fin m) (Fin m) ℂ)} {μG μS ν : Measure (MtM m)}
    (h : QuotientSetting G S μG μS ν) : ∀ᵐ x ∂ν, Matrix.of x ∈ G := by sorry
