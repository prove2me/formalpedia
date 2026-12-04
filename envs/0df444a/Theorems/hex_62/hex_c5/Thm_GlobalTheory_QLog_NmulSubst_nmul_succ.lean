-- Prove2me | Theorems.hex_62.hex_c5.Thm_GlobalTheory_QLog_NmulSubst_nmul_succ
-- name    : GlobalTheory.QLog.NmulSubst.nmul_succ
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:29:18.677313+00:00
-- url     : https://prove2.me/theorems/62c5bde3-29f8-5295-8723-08a7733dfa2c
-- title:
--   Nmul Subst: nmul succ
-- statement:
--   The Nmul Subst construction uses the nmul succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubstFormalGroupLawNatMultipleEqCoboundarySum.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubstFormalGroupLawNatMultipleEqCoboundarySum.lean#L29-L32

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

theorem GlobalTheory.QLog.NmulSubst.nmul_succ {R : Type} [CommRing R] {d : ℕ} (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R)
    (k : ℕ) : nmul μ (k + 1) = op μ (nmul μ k) (fun i => X i) := by sorry
