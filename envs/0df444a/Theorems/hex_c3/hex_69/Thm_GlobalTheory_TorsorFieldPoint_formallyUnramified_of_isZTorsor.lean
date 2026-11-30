-- Prove2me | Theorems.hex_c3.hex_69.Thm_GlobalTheory_TorsorFieldPoint_formallyUnramified_of_isZTorsor
-- name    : GlobalTheory.TorsorFieldPoint.formallyUnramified_of_isZTorsor
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:49:00.725453+00:00
-- url     : https://prove2.me/theorems/c369729c-7d31-5c47-8fa4-3327c3b2f21d
-- title:
--   Torsor Field Point: formally Unramified of is ZTorsor
-- statement:
--   The Torsor Field Point construction uses the formally Unramified of is ZTorsor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZmodTorsorExistsPointFiniteSeparable.lean#L17-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZmodTorsorExistsPointFiniteSeparable.lean#L17-L38

import Mathlib
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivial
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_d5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureFiniteEtale
import Definitions.hex_56.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointAtZero
import Definitions.hex_63.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZmodTorsorExistsPointFiniteSeparable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TorsorFieldPoint
open IsLocalRing Polynomial
open scoped TensorProduct

theorem GlobalTheory.TorsorFieldPoint.formallyUnramified_of_isZTorsor (B D : Type) [CommRing B] [CommRing D]
    [Algebra B D] (q : ℕ) (hq : 0 < q) (act : Multiplicative (ZMod q) →* (D ≃ₐ[B] D))
    (h : _root_.GlobalTheory.KeyOriginCut.IsZTorsor B D q act) : Algebra.FormallyUnramified B D := by sorry
