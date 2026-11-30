-- Prove2me | Theorems.hex_6a.hex_80.Thm_PositivityTheory_RgUd_TP_Loc_Uni_det_mulLeft_eq
-- name    : PositivityTheory.RgUd.TP.Loc.Uni.det_mulLeft_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:47:04.471127+00:00
-- url     : https://prove2.me/theorems/6a809ee1-9737-5d4b-93ec-9e7002bc761d
-- title:
--   Uni: det mul Left eq
-- statement:
--   The Uni construction uses the det mul Left eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/LocalTraceForms/SymmetricIndices/DetMulLeftEq.lean#L14-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/LocalTraceForms/SymmetricIndices/DetMulLeftEq.lean#L14-L55

import Definitions.hex_4d.hex_3c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_TraceForm
import Definitions.hex_f5.hex_ce.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_SliceVanishing_IsClosedGzS
import Definitions.hex_fe.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_LocalTraceForms_SymmetricIndices_DetMulLeftEq
import Theorems.hex_22.hex_8e.Thm_PositivityTheory_RgUd_T_Desc_UniPf_det_mulLeft_eq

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
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Loc PositivityTheory.RgUd.TP.Loc.Uni
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc.SLF
variable {k : Type} [Field k] {n : ℕ}

theorem PositivityTheory.RgUd.TP.Loc.Uni.det_mulLeft_eq (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (τ : Matrix (Fin n) (Fin n) k →ₗ[k] k)
    (hsym : ∀ x ∈ Bz Z, ∀ y ∈ Bz Z, τ (x * y) = τ (y * x))
    (hnd : ∀ x ∈ Bz Z, (∀ y ∈ Bz Z, τ (x * y) = 0) → x = 0)
    (a : Subalgebra.centralizer k (Z : Set (Matrix (Fin n) (Fin n) k))) :
    LinearMap.det (LinearMap.mulLeft k a) = LinearMap.det (LinearMap.mulRight k a) := by sorry
