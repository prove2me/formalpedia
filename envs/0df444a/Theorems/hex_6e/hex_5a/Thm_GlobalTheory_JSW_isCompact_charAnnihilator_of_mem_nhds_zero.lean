-- Prove2me | Theorems.hex_6e.hex_5a.Thm_GlobalTheory_JSW_isCompact_charAnnihilator_of_mem_nhds_zero
-- name    : GlobalTheory.JSW.isCompact_charAnnihilator_of_mem_nhds_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:39:24.747591+00:00
-- url     : https://prove2.me/theorems/6e5a7f13-b16b-5ead-ba93-0f3169bb7b10
-- title:
--   JSW: is Compact char Annihilator of mem nhds zero
-- statement:
--   The JSW construction uses the is Compact char Annihilator of mem nhds zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCompactCharAnnihilatorOfMemNhdsZero.lean#L7-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCompactCharAnnihilatorOfMemNhdsZero.lean#L7-L46

import Mathlib
import Definitions.hex_41.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSupportComp
import Definitions.hex_57.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactCharAnnihilatorOfMemNhdsZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology
open GlobalTheory GlobalTheory.JSW

theorem GlobalTheory.JSW.isCompact_charAnnihilator_of_mem_nhds_zero {F : Type} [NormedField F] [ProperSpace F] (ψ : AddChar F ℂ)
    (hlc : IsLocallyConstant ψ) (hψ : ψ ≠ 1) {ι : Type} [Fintype ι] (L : Set (ι → F))
    (hL : L ∈ nhds (0 : ι → F)) :
    IsCompact {r : ι → F | ∀ y ∈ L, ψ (r ⬝ᵥ y) = 1} := by sorry
