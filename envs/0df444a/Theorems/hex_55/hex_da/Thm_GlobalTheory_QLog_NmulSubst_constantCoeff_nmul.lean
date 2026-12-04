-- Prove2me | Theorems.hex_55.hex_da.Thm_GlobalTheory_QLog_NmulSubst_constantCoeff_nmul
-- name    : GlobalTheory.QLog.NmulSubst.constantCoeff_nmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T07:04:50.794512+00:00
-- url     : https://prove2.me/theorems/55da3610-dd57-5486-b869-d25daaaaff47
-- title:
--   Nmul Subst: constant Coeff nmul
-- statement:
--   The Nmul Subst construction uses the constant Coeff nmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubstFormalGroupLawNatMultipleEqCoboundarySum.lean#L34-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubstFormalGroupLawNatMultipleEqCoboundarySum.lean#L34-L46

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

theorem GlobalTheory.QLog.NmulSubst.constantCoeff_nmul {R : Type} [CommRing R] {d : ℕ}
    (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R) (hμ : ∀ i, constantCoeff (μ i) = 0) (n : ℕ) :
    ∀ i, constantCoeff (nmul μ n i) = 0 := by sorry
