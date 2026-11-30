-- Prove2me | Theorems.hex_4b.hex_a7.Thm_GlobalTheory_LocAcyc_Translate_exists_X_sub_C_mem
-- name    : GlobalTheory.LocAcyc.Translate.exists_X_sub_C_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:43:52.317226+00:00
-- url     : https://prove2.me/theorems/4ba7e3b0-1ee1-5008-a13f-065531e33924
-- title:
--   Translate: exists X sub C mem
-- statement:
--   The Translate construction uses the exists X sub C mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsorTrivialClosedPointsOfOriginClosedFibre.lean#L32-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsorTrivialClosedPointsOfOriginClosedFibre.lean#L32-L54

import Mathlib
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivial
import Definitions.hex_73.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRootSubMemOfEvalMem
import Definitions.hex_29.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorTrivialClosedPointsOfOriginClosedFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open GlobalTheory GlobalTheory.LocAcyc GlobalTheory.LocAcyc.Translate

theorem GlobalTheory.LocAcyc.Translate.exists_X_sub_C_mem (T : Type) [CommRing T] [IsLocalRing T] [IsAlgClosed (ResidueField T)]
    (P : Ideal T[X]) [hPp : P.IsPrime] (hP : P.comap (C : T →+* T[X]) = maximalIdeal T)
    (hne : P ≠ (maximalIdeal T).map (C : T →+* T[X])) : ∃ c : T, X - C c ∈ P := by sorry
