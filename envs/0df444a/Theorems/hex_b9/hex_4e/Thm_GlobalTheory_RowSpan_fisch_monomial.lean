-- Prove2me | Theorems.hex_b9.hex_4e.Thm_GlobalTheory_RowSpan_fisch_monomial
-- name    : GlobalTheory.RowSpan.fisch_monomial
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T04:11:26.501811+00:00
-- url     : https://prove2.me/theorems/b94e249d-0b48-4ec0-995d-df8d7ee3ac1d
-- title:
--   Row Span: fisch monomial
-- statement:
--   The Row Span construction uses the fisch monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/EqZeroOfFischSelf.lean#L87-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/EqZeroOfFischSelf.lean#L87-L91

import Mathlib
import Definitions.hex_e6.hex_fd.Def_Formalism_LocalToGlobal_ProjectiveLattices_RowDeg
import Definitions.hex_ad.hex_45.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_InvariantOperatorValueTriangularChange
import Definitions.hex_39.hex_34.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_EqZeroOfFischSelf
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
open GlobalTheory GlobalTheory.RowSpan
open MvPolynomial Formalism.L2.Pj
variable {T : Type} {r : T → ℕ} {n : ℕ} {k : Type} [Field k]
variable {σ : Type}

theorem GlobalTheory.RowSpan.fisch_monomial (m : σ →₀ ℕ) (a : ℚ) (Q : MvPolynomial σ ℚ) :
    fisch (monomial m a) Q = a * (((m.prod fun _ e => e.factorial : ℕ) : ℚ) * Q.coeff m) := by sorry
