-- Prove2me | Theorems.hex_a7.hex_68.Thm_GlobalTheory_finite_quotient_of_isLat_le
-- name    : GlobalTheory.finite_quotient_of_isLat_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:28:32.400481+00:00
-- url     : https://prove2.me/theorems/a768493f-3f46-49f5-b0c3-b71e94dd5d64
-- title:
--   Global Theory: finite quotient of is Lat le
-- statement:
--   The Global Theory construction uses the finite quotient of is Lat le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteQuotientOfIsLatLe.lean#L43-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteQuotientOfIsLatLe.lean#L43-L47

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_ab.hex_be.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAddFundamentalDomainLatticeDomain
import Definitions.hex_db.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteQuotientOfIsLatLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
open GlobalTheory

theorem GlobalTheory.finite_quotient_of_isLat_le :
    ∀ {g : ℕ} (M M' : Submodule ℤ (Fl g)), IsLat M → IsLat M' → M ≤ M' →
      Finite (↥M' ⧸ M.submoduleOf M') := by sorry
