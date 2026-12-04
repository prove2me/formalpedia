-- Prove2me | Theorems.hex_8d.hex_e3.Thm_GlobalTheory_JSW_schur_padTo_eq_jtDet
-- name    : GlobalTheory.JSW.schur_padTo_eq_jtDet
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:38:49.091499+00:00
-- url     : https://prove2.me/theorems/8de3090e-df98-5944-804e-6c7436d800c1
-- title:
--   JSW: schur pad To eq jt Det
-- statement:
--   The JSW construction uses the schur pad To eq jt Det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SchurPolynomialPadZerosEqJacobiTrudiDeterminant.lean#L39-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SchurPolynomialPadZerosEqJacobiTrudiDeterminant.lean#L39-L42

import Mathlib
import Definitions.hex_07.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurEqJtDet
import Definitions.hex_dc.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurPolynomialPadZerosEqJacobiTrudiDeterminant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.JSW

theorem GlobalTheory.JSW.schur_padTo_eq_jtDet {m n : ℕ} (hmn : m ≤ n) (l : Fin m → ℕ) :
    schur n (padTo hmn l) = jtDet m (fun k => MvPolynomial.hsymm (Fin n) ℤ k) l := by sorry
