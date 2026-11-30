-- Prove2me | Theorems.hex_62.hex_cc.Thm_GlobalTheory_T_torsor_base_change_zmod
-- name    : GlobalTheory.T.torsor_base_change_zmod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:48:54.258362+00:00
-- url     : https://prove2.me/theorems/62cc9cc6-fe9e-52f4-89da-248beb86c056
-- title:
--   T: torsor base change zmod
-- statement:
--   The T construction uses the torsor base change zmod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsorBaseChangeZmodStatement.lean#L7-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsorBaseChangeZmodStatement.lean#L7-L12

import Mathlib
import Definitions.hex_6d.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorBaseChangeZmod
import Mathlib
import Definitions.hex_a4.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenFibMapAlgebraMap
import Definitions.hex_34.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorBaseChangeZmodStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.torsor_base_change_zmod : ∀ (U B : Type) [CommRing U] [CommRing B] [Algebra U B] (q : ℕ) (D : Type) [CommRing D]
    [Algebra U D] (act : Multiplicative (ZMod q) →* (D ≃ₐ[U] D)), 0 < q →
    GlobalTheory.LocAcyc.IsZModTorsor U D q act →
    ∃ actB : Multiplicative (ZMod q) →* (TensorProduct U B D ≃ₐ[B] TensorProduct U B D),
      GlobalTheory.LocAcyc.IsZModTorsor B (TensorProduct U B D) q actB := by sorry
