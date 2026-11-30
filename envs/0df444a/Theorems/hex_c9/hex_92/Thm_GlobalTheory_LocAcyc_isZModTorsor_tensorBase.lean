-- Prove2me | Theorems.hex_c9.hex_92.Thm_GlobalTheory_LocAcyc_isZModTorsor_tensorBase
-- name    : GlobalTheory.LocAcyc.isZModTorsor_tensorBase
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:46:40.671047+00:00
-- url     : https://prove2.me/theorems/c9928ba2-7c74-5b88-aa2c-ccf4661ea8ad
-- title:
--   Loc Acyc: is ZMod Torsor tensor Base
-- statement:
--   The Loc Acyc construction uses the is ZMod Torsor tensor Base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsorBaseChangeZmod.lean#L31-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsorBaseChangeZmod.lean#L31-L65

import Mathlib
import Definitions.hex_a4.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenFibMapAlgebraMap
import Definitions.hex_6d.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorBaseChangeZmod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LocAcyc

theorem GlobalTheory.LocAcyc.isZModTorsor_tensorBase (U B : Type) [CommRing U] [CommRing B] [Algebra U B] (q : ℕ)
    (D : Type) [CommRing D] [Algebra U D] (act : Multiplicative (ZMod q) →* (D ≃ₐ[U] D))
    (hq : 0 < q) (hD : IsZModTorsor U D q act) :
    IsZModTorsor B (B ⊗[U] D) q (zmodTensorAct U B q D act) := by sorry
