-- Prove2me | Theorems.hex_d8.hex_94.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleHilbert_tensorSub_const_219efe405c87
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleHilbert_tensorSub_const_219efe405c87
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:35:02.515417+00:00
-- url     : https://prove2.me/theorems/d89412d7-ecc1-5749-a50a-bea6353d3c85
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Very Ample Hilbert tensor Sub const 219efe405c87: P2 M Ground Theory Heights  Heights Kleiman Very Ample Hilbert tensor Sub const 219efe405c87
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Very Ample Hilbert tensor Sub const 219efe405c87 construction uses the P2 M Ground Theory Heights  Heights Kleiman Very Ample Hilbert tensor Sub const 219efe405c87 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PVeryAmpleHilbert.lean#L84-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PVeryAmpleHilbert.lean#L84-L94

import Mathlib
import Definitions.hex_de.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_VeryAmpleHilbertSt
import Definitions.hex_36.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_VeryAmpleSnapperSt
import Definitions.hex_85.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RestrLenPrimeOfEqFinrank
import Definitions.hex_c1.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmpleHilbert
import Theorems.hex_7a.hex_30.Thm_GroundTheory_Arith_Toric_LowerBound_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open Filter
noncomputable section
universe u w
open GroundTheory.Heights₂.Heights.Kleiman.VeryAmpleHilbert
variable {k : Type u} [Field k] {Ω : Type w} [Field Ω] [Algebra k Ω] {N : ℕ} {x : Fin (N + 1) → Ω}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleHilbert_tensorSub_const_219efe405c87 (Q : SubSystem k x Ω) {n : ℕ} (T : Finset (Fin n)) :
    tensorSub (fun _ : Fin n => Q) T = Q.pow T.card := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«VeryAmpleHilbert».«tensorSub_const» := P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleHilbert_tensorSub_const_219efe405c87
