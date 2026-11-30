-- Prove2me | Theorems.hex_66.hex_6a.Thm_GlobalTheory_IndexTranspose_idx_transpose
-- name    : GlobalTheory.IndexTranspose.idx_transpose
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:55:18.618711+00:00
-- url     : https://prove2.me/theorems/666ae4da-ac31-43f5-bdeb-c7b4b9bec977
-- title:
--   Index Transpose: idx transpose
-- statement:
--   The Index Transpose construction uses the idx transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RelIndexStandardLatticeTransposeInvDvr.lean#L98-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RelIndexStandardLatticeTransposeInvDvr.lean#L98-L138

import Mathlib
import Definitions.hex_98.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMulEqMulDiagonal
import Definitions.hex_fb.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RelIndexStandardLatticeTransposeInvDvr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.IndexTranspose
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {r : ℕ}

theorem GlobalTheory.IndexTranspose.idx_transpose [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K]
    (g : Matrix (Fin r) (Fin r) K) (hg : g.det ≠ 0) : idx O gᵀ = idx O g := by sorry
