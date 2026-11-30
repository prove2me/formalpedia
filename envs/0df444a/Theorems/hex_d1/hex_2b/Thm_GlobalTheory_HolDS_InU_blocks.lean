-- Prove2me | Theorems.hex_d1.hex_2b.Thm_GlobalTheory_HolDS_InU_blocks
-- name    : GlobalTheory.HolDS.InU.blocks
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:38:27.089838+00:00
-- url     : https://prove2.me/theorems/d12bddb1-e9c3-59ef-a36b-6f090b97b5f4
-- title:
--   In U: blocks
-- statement:
--   The In U construction uses the blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/InstSecondCountable.lean#L79-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/InstSecondCountable.lean#L79-L91

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_ae.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_BlockOrderedSquareIntegrable
import Definitions.hex_e4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InstSecondCountable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Matrix MeasureTheory
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.HolDS
variable {p q : ℕ}

theorem GlobalTheory.HolDS.InU.blocks {x : Mat p q} (h : InU x) :
    x.toBlocks₁₁ᴴ * x.toBlocks₁₁ = 1 + x.toBlocks₂₁ᴴ * x.toBlocks₂₁ ∧
    x.toBlocks₁₁ᴴ * x.toBlocks₁₂ = x.toBlocks₂₁ᴴ * x.toBlocks₂₂ ∧
    x.toBlocks₂₂ᴴ * x.toBlocks₂₂ = 1 + x.toBlocks₁₂ᴴ * x.toBlocks₁₂ := by sorry
