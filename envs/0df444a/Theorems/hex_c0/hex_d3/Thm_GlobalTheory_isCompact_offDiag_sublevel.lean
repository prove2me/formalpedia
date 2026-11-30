-- Prove2me | Theorems.hex_c0.hex_d3.Thm_GlobalTheory_isCompact_offDiag_sublevel
-- name    : GlobalTheory.isCompact_offDiag_sublevel
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:28:18.45193+00:00
-- url     : https://prove2.me/theorems/c0d3e32d-e008-4aca-80f7-2e3c1b32b903
-- title:
--   Global Theory: is Compact off Diag sublevel
-- statement:
--   The Global Theory construction uses the is Compact off Diag sublevel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCompactPseudoUnitaryOffDiagNormSublevel.lean#L99-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCompactPseudoUnitaryOffDiagNormSublevel.lean#L99-L118

import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_c1.hex_94.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexificationHolds
import Definitions.hex_a5.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactPseudoUnitaryOffDiagNormSublevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open Formalism.REAL (UJ KG toM toMK muK expG inG Jm Kset)
open GlobalTheory
open Formalism.REAL

theorem GlobalTheory.isCompact_offDiag_sublevel : ∀ (n : ℕ) (ε : Fin n → Bool) (C : ℝ),
    IsCompact {g : UJ ε | ∑ z : {z : Fin n × Fin n // ε z.1 = true ∧ ε z.2 = false},
      ‖(toM g) z.1.1 z.1.2‖ ^ 2 ≤ C} := by sorry
