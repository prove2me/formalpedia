-- Prove2me | Theorems.hex_4c.hex_ab.Thm_GlobalTheory_FlagMeas_DetAdj_detOn_conjTranspose
-- name    : GlobalTheory.FlagMeas.DetAdj.detOn_conjTranspose
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:35:21.328052+00:00
-- url     : https://prove2.me/theorems/4cabb061-1abb-43cd-9039-4abaf39afc3b
-- title:
--   Det Adj: det On conj Transpose
-- statement:
--   The Det Adj construction uses the det On conj Transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AbsDetOnStableSubspaceConjTranspose.lean#L24-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AbsDetOnStableSubspaceConjTranspose.lean#L24-L57

import Mathlib
import Definitions.hex_84.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DefClassNum
import Definitions.hex_38.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AbsDetOnStableSubspaceConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder
open GlobalTheory GlobalTheory.FlagMeas GlobalTheory.FlagMeas.DetAdj

theorem GlobalTheory.FlagMeas.DetAdj.detOn_conjTranspose : ∀ (n : ℕ) (g : Matrix (Fin n) (Fin n) ℂ) (V : Submodule ℂ (Fin n → ℂ)),
    (∀ y ∈ V, g *ᵥ y ∈ V) → (∀ y ∈ V, gᴴ *ᵥ y ∈ V) →
      GlobalTheory.FlagMeas.detOn gᴴ V = GlobalTheory.FlagMeas.detOn g V := by sorry
