-- Prove2me | Theorems.hex_68.hex_88.Thm_GlobalTheory_LowIrr_eig_inl
-- name    : GlobalTheory.LowIrr.eig_inl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:47:21.750483+00:00
-- url     : https://prove2.me/theorems/6888900d-9567-50ab-b0ae-a3ef3950fa60
-- title:
--   Low Irr: eig inl
-- statement:
--   The Low Irr construction uses the eig inl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffFockAct1Diag.lean#L23-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffFockAct1Diag.lean#L23-L30

import Mathlib
import Definitions.hex_b9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EabIsKCInr
import Definitions.hex_ef.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffFockAct1Diag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions.TH
noncomputable section
open GlobalTheory GlobalTheory.LowIrr

theorem GlobalTheory.LowIrr.eig_inl {P Q R S : ℕ} (i : Fin P) (α : Ln P Q R S →₀ ℕ) :
    (∑ c, lineSign (Sum.inl i : Ix P Q) c * (((α (Sum.inl i, c) : ℕ) : ℂ) + 1 / 2)) =
      ((∑ c : Fin R, α (Sum.inl i, Sum.inl c) : ℕ) : ℂ) - ((∑ d : Fin S, α (Sum.inl i, Sum.inr d) : ℕ) : ℂ)
        + ((R : ℂ) - S) / 2 := by sorry
