-- Prove2me | Theorems.hex_66.hex_14.Thm_GlobalTheory_KummerEisensteinGalois_glFibre_val_map
-- name    : GlobalTheory.KummerEisensteinGalois.glFibre_val_map
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:54:44.631201+00:00
-- url     : https://prove2.me/theorems/66144987-4def-414f-8b8a-18a45845abf7
-- title:
--   Kummer Eisenstein Galois: gl Fibre val map
-- statement:
--   The Kummer Eisenstein Galois construction uses the gl Fibre val map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SumGl2FirstColumnUnitSetSuccFibre.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SumGl2FirstColumnUnitSetSuccFibre.lean#L11-L13

import Mathlib
import Definitions.hex_25.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PieceEqPieceT
import Definitions.hex_8c.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumGl2FirstColumnUnitSetSuccFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.KummerEisensteinGalois Finset
open scoped Classical
open GlobalTheory GlobalTheory.KummerEisensteinGalois

theorem GlobalTheory.KummerEisensteinGalois.glFibre_val_map {p n : ℕ} [NeZero p] (x : ZMod (p ^ (n + 1))) :
    (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)) x).val = x.val % p ^ n := by sorry
