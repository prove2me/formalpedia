-- Prove2me | Theorems.hex_aa.hex_bd.Thm_GlobalTheory_LocAcyc_zmodTensorAct_tmul
-- name    : GlobalTheory.LocAcyc.zmodTensorAct_tmul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:46:40.675177+00:00
-- url     : https://prove2.me/theorems/aabdd632-d3fb-59a9-90a5-6e2ca1094d99
-- title:
--   Loc Acyc: zmod Tensor Act tmul
-- statement:
--   The Loc Acyc construction uses the zmod Tensor Act tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsorBaseChangeZmod.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsorBaseChangeZmod.lean#L26-L29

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

theorem GlobalTheory.LocAcyc.zmodTensorAct_tmul (U B : Type) [CommRing U] [CommRing B] [Algebra U B] (q : ℕ)
    (D : Type) [CommRing D] [Algebra U D] (act : Multiplicative (ZMod q) →* (D ≃ₐ[U] D))
    (b : B) (x : D) (g : Multiplicative (ZMod q)) :
    zmodTensorAct U B q D act g (b ⊗ₜ x) = b ⊗ₜ act g x := by sorry
