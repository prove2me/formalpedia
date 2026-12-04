-- Prove2me | Theorems.hex_b6.hex_d0.Thm_GlobalTheory_LowIrr_coeff_fockAct1_diag
-- name    : GlobalTheory.LowIrr.coeff_fockAct1_diag
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T04:06:57.205374+00:00
-- url     : https://prove2.me/theorems/b6d0a8dd-33be-591e-88a7-e68fcf87420f
-- title:
--   Low Irr: coeff fock Act1 diag
-- statement:
--   The Low Irr construction uses the coeff fock Act1 diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffFockAct1Diag.lean#L10-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffFockAct1Diag.lean#L10-L21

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

theorem GlobalTheory.LowIrr.coeff_fockAct1_diag {P Q R S : ℕ} (a : Ix P Q) (f : Pol P Q R S) (α : Ln P Q R S →₀ ℕ) :
    coeff α (fockAct1 P Q R S (Eab a a) f) =
      (∑ c, lineSign a c * (((α (a, c) : ℕ) : ℂ) + 1 / 2)) * coeff α f := by sorry
