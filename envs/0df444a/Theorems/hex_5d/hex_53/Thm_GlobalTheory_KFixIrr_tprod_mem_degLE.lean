-- Prove2me | Theorems.hex_5d.hex_53.Thm_GlobalTheory_KFixIrr_tprod_mem_degLE
-- name    : GlobalTheory.KFixIrr.tprod_mem_degLE
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T16:22:04.971153+00:00
-- url     : https://prove2.me/theorems/5d53a792-1ef9-596c-9a90-b62c88c98b4e
-- title:
--   KFix Irr: tprod mem deg LE
-- statement:
--   The KFix Irr construction uses the tprod mem deg LE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TprodMemDegLE.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TprodMemDegLE.lean#L31-L33

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_8f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemDegLE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.RealLift
open GlobalTheory GlobalTheory.KFixIrr
variable (ι : Type) [Fintype ι] (P Q R S : ℕ)
variable {ι P Q R S}

theorem GlobalTheory.KFixIrr.tprod_mem_degLE (f : ι → Formalism.BasicNotions.TH.Pol P Q R S) {k : ℕ} (h : ∑ w, (f w).totalDegree ≤ k) :
    PiTensorProduct.tprod ℂ f ∈ degLE ι P Q R S k := by sorry
