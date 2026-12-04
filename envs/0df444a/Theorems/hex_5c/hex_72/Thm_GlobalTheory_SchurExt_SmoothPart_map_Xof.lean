-- Prove2me | Theorems.hex_5c.hex_72.Thm_GlobalTheory_SchurExt_SmoothPart_map_Xof
-- name    : GlobalTheory.SchurExt.SmoothPart.map_Xof
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T05:31:22.091496+00:00
-- url     : https://prove2.me/theorems/5c72c3eb-5295-5b8b-baf0-6e181350fcc8
-- title:
--   Smooth Part: map Xof
-- statement:
--   The Smooth Part construction uses the map Xof property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContDiffOnChartSchurComplementExtension.lean#L61-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContDiffOnChartSchurComplementExtension.lean#L61-L63

import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_bc.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContDiffOnChartSchurComplementExtension
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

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
noncomputable section
open GlobalTheory GlobalTheory.SchurExt GlobalTheory.SchurExt.SmoothPart
variable {R S : Type} [CommRing R] [CommRing S] (p : R →+* S) {m r : ℕ}

theorem GlobalTheory.SchurExt.SmoothPart.map_Xof (M : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) R) (h : IsUnit (Dof M).det) :
    (Xof M).map p = Xof (M.map p) := by sorry
