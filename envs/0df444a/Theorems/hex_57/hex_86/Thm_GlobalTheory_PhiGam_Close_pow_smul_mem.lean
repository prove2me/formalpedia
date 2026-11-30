-- Prove2me | Theorems.hex_57.hex_86.Thm_GlobalTheory_PhiGam_Close_pow_smul_mem
-- name    : GlobalTheory.PhiGam.Close.pow_smul_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:57:20.127802+00:00
-- url     : https://prove2.me/theorems/5786ae53-5a40-4f3f-9c60-b786ba0781c6
-- title:
--   Close: pow smul mem
-- statement:
--   The Close construction uses the pow smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CloseVectorNeZero.lean#L49-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CloseVectorNeZero.lean#L49-L58

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_00.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CloseVectorNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PhiGam
open scoped LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.Close
variable {k : Type} [Field k]
variable {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V] [Module k V]
  [IsScalarTower k⟦X⟧ k⸨X⸩ V]
open scoped LaurentSeries PowerSeries
variable {k : Type} [Field k]
variable {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V] [Module k V]
  [IsScalarTower k⟦X⟧ k⸨X⸩ V]
omit [Module k V]

theorem GlobalTheory.PhiGam.Close.pow_smul_mem {N : Submodule k⟦X⟧ V} {a b : ℕ} (hab : a ≤ b) {x : V}
    (h : _root_.GlobalTheory.PhiGam.vv k ^ a • x ∈ N) :
    _root_.GlobalTheory.PhiGam.vv k ^ b • x ∈ N := by sorry
