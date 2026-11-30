-- Prove2me | Theorems.hex_b4.hex_f6.Thm_GlobalTheory_CuspInv_torVal_inv
-- name    : GlobalTheory.CuspInv.torVal_inv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T20:39:06.541985+00:00
-- url     : https://prove2.me/theorems/b4f61f98-e3c7-587d-907f-76155d8b312c
-- title:
--   Cusp Inv: tor Val inv
-- statement:
--   The Cusp Inv construction uses the tor Val inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GreenCuspidalCharacterCoxeterTorusInvEqAtInverse.lean#L72-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GreenCuspidalCharacterCoxeterTorusInvEqAtInverse.lean#L72-L87

import Mathlib
import Definitions.hex_96.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_LevelCuspCharacters
import Definitions.hex_9a.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GreenCuspidalCharacterCoxeterTorusInvEqAtInverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
noncomputable section
open GlobalTheory GlobalTheory.CuspInv
open GlobalTheory.IndefiniteRowSideFullHecke

theorem GlobalTheory.CuspInv.torVal_inv {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d : ℕ} (θ : LevelCuspCharacters.Tor p d →* Kˣ)
    (z : LevelCuspCharacters.Fbar p) : LevelCuspCharacters.torVal θ⁻¹ z = LevelCuspCharacters.torVal θ z⁻¹ := by sorry
