-- Prove2me | Theorems.hex_7e.hex_44.Thm_GlobalTheory_CuspGeo_MulCoord_mulMat_transpose
-- name    : GlobalTheory.CuspGeo.MulCoord.mulMat_transpose
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:39:59.514983+00:00
-- url     : https://prove2.me/theorems/7e44e238-7608-5f8e-8ce2-f423c95e3ac0
-- title:
--   Mul Coord: mul Mat transpose
-- statement:
--   The Mul Coord construction uses the mul Mat transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MulMatTranspose.lean#L72-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MulMatTranspose.lean#L72-L78

import Definitions.hex_e9.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsRealCoord
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_18.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MulMatTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Formalism.MainNotions.S GlobalTheory.CuspGeo GlobalTheory.ClassFin
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.CuspGeo GlobalTheory.CuspGeo.MulCoord
variable (I : AutInst)
variable {I}

theorem GlobalTheory.CuspGeo.MulCoord.mulMat_transpose {N : ℕ} (ρ : (InfinitePlace I.F → Fin I.n → ℂ) ≃ₗ[ℝ] (Fin N → ℝ))
    (hρ : IsRealCoord I ρ) (c : InfinitePlace I.F → ℂ) :
    (mulMat ρ c)ᵀ = mulMat ρ (fun v => starRingEnd ℂ (c v)) := by sorry
