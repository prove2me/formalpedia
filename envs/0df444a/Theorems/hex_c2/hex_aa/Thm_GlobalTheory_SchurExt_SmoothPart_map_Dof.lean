-- Prove2me | Theorems.hex_c2.hex_aa.Thm_GlobalTheory_SchurExt_SmoothPart_map_Dof
-- name    : GlobalTheory.SchurExt.SmoothPart.map_Dof
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:34:43.220153+00:00
-- url     : https://prove2.me/theorems/c2aa2e5a-bb57-599c-91ae-3e156dfdbd53
-- title:
--   Smooth Part: map Dof
-- statement:
--   The Smooth Part construction uses the map Dof property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContDiffOnChartSchurComplementExtension.lean#L73-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContDiffOnChartSchurComplementExtension.lean#L73-L74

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

theorem GlobalTheory.SchurExt.SmoothPart.map_Dof (M : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) R) :
    (Dof M).map p = Dof (M.map p) := by sorry
