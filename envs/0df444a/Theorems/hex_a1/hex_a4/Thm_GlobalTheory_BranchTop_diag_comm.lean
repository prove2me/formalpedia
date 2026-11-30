-- Prove2me | Theorems.hex_a1.hex_a4.Thm_GlobalTheory_BranchTop_diag_comm
-- name    : GlobalTheory.BranchTop.diag_comm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T20:35:14.633072+00:00
-- url     : https://prove2.me/theorems/a1a40059-5f73-4550-92dd-1650fc917444
-- title:
--   Branch Top: diag comm
-- statement:
--   The Branch Top construction uses the diag comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieCommutatorActionInvariant.lean#L89-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieCommutatorActionInvariant.lean#L89-L109

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_ef.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieCommutatorActionInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BranchTop
open Formalism.BasicNotions.TH
variable {R S : ℕ}
variable (r₀ : Fin R) (s₀ : Fin S)

theorem GlobalTheory.BranchTop.diag_comm {L : Mat R S} (hL : Supp (lowP r₀ s₀) L) :
    (Eab (.inl r₀) (.inl r₀) + Eab (.inr s₀) (.inr s₀)) * L -
      L * (Eab (.inl r₀) (.inl r₀) + Eab (.inr s₀) (.inr s₀)) = -L := by sorry
