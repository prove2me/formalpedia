-- Prove2me | Theorems.hex_7f.hex_b7.Thm_GlobalTheory_BKReal_Conn_pow_apply_smul_nsmul
-- name    : GlobalTheory.BKReal.Conn.pow_apply_smul_nsmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:14:56.294262+00:00
-- url     : https://prove2.me/theorems/7fb74add-e04b-59e6-9111-5788f3861ffb
-- title:
--   Conn: pow apply smul nsmul
-- statement:
--   The Conn construction uses the pow apply smul nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NablaPowApplySmulLeibniz.lean#L7-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NablaPowApplySmulLeibniz.lean#L7-L24

import Mathlib
import Definitions.hex_cc.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIterateDerivative
import Definitions.hex_d4.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NablaPowApplySmulLeibniz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal Matrix
open GlobalTheory GlobalTheory.BKReal GlobalTheory.BKReal.Conn

theorem GlobalTheory.BKReal.Conn.pow_apply_smul_nsmul {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
    [IsUnitBall O K] {l e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {P : PhiMod O K l e a ι} (C : Conn P)
    (k : ℕ) (f : ZMod a → K⟦X⟧) (v : Vec K a ι) :
    (C.nabla ^ k) (f • v) = ∑ p ∈ Finset.range (k + 1),
      k.choose p • ((fun τ => (⇑(derivative K))^[p] (f τ)) • (C.nabla ^ (k - p)) v) := by sorry
