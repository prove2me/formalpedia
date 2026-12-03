-- Prove2me | Theorems.hex_88.hex_f8.Thm_GlobalTheory_MemLoc_KerAll_dvd_of_forall
-- name    : GlobalTheory.MemLoc.KerAll.dvd_of_forall
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T06:59:31.07464+00:00
-- url     : https://prove2.me/theorems/88f815cb-0939-509f-9fd4-2d296035833b
-- title:
--   Ker All: dvd of forall
-- statement:
--   The Ker All construction uses the dvd of forall property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TeichmullerTiltMinusOneDvdOfThetaFrobeniusZero.lean#L139-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TeichmullerTiltMinusOneDvdOfThetaFrobeniusZero.lean#L139-L157

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_58.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FontaineThetaEqZeroIffFontaineXiElementDvd
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_04.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TeichmullerTiltMinusOneDvdOfThetaFrobeniusZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.KerAll
open Ideal
variable {l : ℕ} [hl : Fact l.Prime]

theorem GlobalTheory.MemLoc.KerAll.dvd_of_forall {x c : Per.Fl l} (hx : x ≠ 0) (h : ∀ n, x ∣ c * rt x n) : x ∣ c := by sorry
