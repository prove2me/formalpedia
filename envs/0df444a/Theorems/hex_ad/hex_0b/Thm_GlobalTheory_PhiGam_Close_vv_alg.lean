-- Prove2me | Theorems.hex_ad.hex_0b.Thm_GlobalTheory_PhiGam_Close_vv_alg
-- name    : GlobalTheory.PhiGam.Close.vv_alg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:07:18.502977+00:00
-- url     : https://prove2.me/theorems/ad0b4133-0bf6-5e6e-a209-2ac42d3c14f6
-- title:
--   Close: vv alg
-- statement:
--   The Close construction uses the vv alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CloseVectorNeZero.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CloseVectorNeZero.lean#L10-L11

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

theorem GlobalTheory.PhiGam.Close.vv_alg : vv k = algebraMap k⟦X⟧ k⸨X⸩ PowerSeries.X := by sorry
