-- Prove2me | Theorems.hex_cc.hex_fc.Thm_GlobalTheory_QLog_NmulSubst_subst_zero_fun
-- name    : GlobalTheory.QLog.NmulSubst.subst_zero_fun
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T07:05:23.252373+00:00
-- url     : https://prove2.me/theorems/ccfc1b79-2aba-5fc7-bd8f-9f4f90ca45b0
-- title:
--   Nmul Subst: subst zero fun
-- statement:
--   The Nmul Subst construction uses the subst zero fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubstFormalGroupLawNatMultipleEqCoboundarySum.lean#L12-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubstFormalGroupLawNatMultipleEqCoboundarySum.lean#L12-L27

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_95.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstFormalGroupLawNatMultipleEqCoboundarySum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
open GlobalTheory GlobalTheory.QLog GlobalTheory.QLog.NmulSubst

theorem GlobalTheory.QLog.NmulSubst.subst_zero_fun {R : Type} [CommRing R] {σ τ : Type} [Finite σ] (g : MvPowerSeries σ R) :
    subst (fun _ : σ => (0 : MvPowerSeries τ R)) g = C (constantCoeff g) := by sorry
