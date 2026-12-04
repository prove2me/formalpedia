-- Prove2me | Theorems.hex_8c.hex_1f.Thm_GlobalTheory_KFixIrr_DegSucc_dg_add
-- name    : GlobalTheory.KFixIrr.DegSucc.dg_add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T03:19:39.934944+00:00
-- url     : https://prove2.me/theorems/8c1f966d-7e20-4143-9eb8-c755e2afb3b0
-- title:
--   Deg Succ: dg add
-- statement:
--   The Deg Succ construction uses the dg add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegreeSuccSpanMultiplication.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegreeSuccSpanMultiplication.lean#L22-L24

import Mathlib
import Definitions.hex_8f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemDegLE
import Definitions.hex_c0.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeSuccSpanMultiplication
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
noncomputable section
open Formalism.BasicNotions.TH GlobalTheory.RealLift MvPolynomial
open GlobalTheory GlobalTheory.KFixIrr GlobalTheory.KFixIrr.DegSucc
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P Q R S : ℕ}

theorem GlobalTheory.KFixIrr.DegSucc.dg_add {σ : Type} (s t : σ →₀ ℕ) :
    ((s + t).sum fun _ e => e) = (s.sum fun _ e => e) + (t.sum fun _ e => e) := by sorry
