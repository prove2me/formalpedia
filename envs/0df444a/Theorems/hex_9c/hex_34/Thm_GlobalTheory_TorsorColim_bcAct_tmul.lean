-- Prove2me | Theorems.hex_9c.hex_34.Thm_GlobalTheory_TorsorColim_bcAct_tmul
-- name    : GlobalTheory.TorsorColim.bcAct_tmul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:46:29.274336+00:00
-- url     : https://prove2.me/theorems/9c3465b9-9483-5eff-be34-962ebc7183b6
-- title:
--   Torsor Colim: bc Act tmul
-- statement:
--   The Torsor Colim construction uses the bc Act tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsZModTorsorIff.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsZModTorsorIff.lean#L27-L29

import Mathlib
import Definitions.hex_a4.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenFibMapAlgebraMap
import Definitions.hex_cc.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZModTorsorIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TorsorColim

theorem GlobalTheory.TorsorColim.bcAct_tmul (S : Type) {R A G : Type} [CommRing R] [CommRing S] [CommRing A] [Algebra R S]
    [Algebra R A] [Monoid G] (act : G →* (A ≃ₐ[R] A)) (g : G) (s : S) (a : A) :
    bcAct S act g (s ⊗ₜ[R] a) = s ⊗ₜ[R] act g a := by sorry

attribute [defeq] GlobalTheory.TorsorColim.bcAct_tmul
