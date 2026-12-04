-- Prove2me | Theorems.hex_a8.hex_f4.Thm_GlobalTheory_NmUnfCol_col_inv_mul
-- name    : GlobalTheory.NmUnfCol.col_inv_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T04:20:39.430484+00:00
-- url     : https://prove2.me/theorems/a8f47953-c5cd-5511-a32a-6d9bb9615c15
-- title:
--   Nm Unf Col: col inv mul
-- statement:
--   The Nm Unf Col construction uses the col inv mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FirstColumnInvFiniteMemCompactOnSupport.lean#L12-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FirstColumnInvFiniteMemCompactOnSupport.lean#L12-L23

import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_ae.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjLowUni
import Definitions.hex_27.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FirstColumnInvFiniteMemCompactOnSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.SchurExt
open scoped ContDiff Topology
open GlobalTheory GlobalTheory.NmUnfCol

theorem GlobalTheory.NmUnfCol.col_inv_mul {E : Type} [Field E] [NumberField E] {a : ℕ}
    (u p : GA E (a + 1)) (hu : u ∈ GlobalTheory.JSW.NA E (a + 1)) (l : Fin (a + 1)) :
    ((p⁻¹ : GA E (a + 1)) : Matrix (Fin (a + 1)) (Fin (a + 1)) (Ad E)) l 0 =
      (((u⁻¹ * p)⁻¹ : GA E (a + 1)) : Matrix (Fin (a + 1)) (Fin (a + 1)) (Ad E)) l 0 := by sorry
