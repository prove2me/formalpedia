-- Prove2me | Theorems.hex_8d.hex_44.Thm_GlobalTheory_KFixIrr_LowStable_fockAct2_mem
-- name    : GlobalTheory.KFixIrr.LowStable.fockAct2_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:14:22.780074+00:00
-- url     : https://prove2.me/theorems/8d445036-57f6-50e1-b754-23b41e381b38
-- title:
--   Low Stable: fock Act2 mem
-- statement:
--   The Low Stable construction uses the fock Act2 mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestDegreeComponentInvariant.lean#L75-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestDegreeComponentInvariant.lean#L75-L88

import Mathlib
import Definitions.hex_10.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemTensSpan
import Definitions.hex_be.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActDualPairCommutingLieActions
import Definitions.hex_be.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestDegreeComponentInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Kronecker
noncomputable section
open Formalism.BasicNotions.TH MvPolynomial
open GlobalTheory GlobalTheory.KFixIrr GlobalTheory.KFixIrr.LowStable

theorem GlobalTheory.KFixIrr.LowStable.fockAct2_mem {P Q R S : ℕ} (Z : Mat R S) (hZ : IsKC Z) :
    fockAct2 P Q R S Z ∈ nonRaising (Ln P Q R S) := by sorry
