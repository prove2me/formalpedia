-- Prove2me | Theorems.hex_ad.hex_11.Thm_GlobalTheory_T_tilt_unit_teichmuller_principal_unit_split
-- name    : GlobalTheory.T.tilt_unit_teichmuller_principal_unit_split
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:42:04.009613+00:00
-- url     : https://prove2.me/theorems/ad1129c2-0335-5aa5-bc57-49388c9f282d
-- title:
--   T: tilt unit teichmuller principal unit split
-- statement:
--   The T construction uses the tilt unit teichmuller principal unit split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TiltUnitTeichmullerPrincipalUnitSplitStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TiltUnitTeichmullerPrincipalUnitSplitStatement.lean#L7-L8

import Mathlib
import Definitions.hex_79.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltUnitTeichmullerPrincipalUnitSplit
import Definitions.hex_44.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisEqZeroOfForallDvd
import Definitions.hex_a5.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltUnitTeichmullerPrincipalUnitSplitStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.tilt_unit_teichmuller_principal_unit_split : ∀ (l : ℕ) [Fact l.Prime] (x : Per.Fl l), IsUnit x → ∃ (ω x₁ : Per.Fl l) (N : ℕ), x = ω * x₁ ∧ GlobalTheory.LogU.InJ (Per.tm (x₁ ^ (l ^ N)) - 1) ∧ ∀ (g : Per.Gq l) (e : Per.Fl l), e.untilt = 1 → Per.σF g x = x * e → Per.σF g ω = ω := by sorry
