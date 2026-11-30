-- Prove2me | Theorems.hex_bb.hex_db.Thm_GlobalTheory_kummer_residue_aeval
-- name    : GlobalTheory.kummer_residue_aeval
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:32:17.374703+00:00
-- url     : https://prove2.me/theorems/bbdb9a4c-7948-462e-9149-49de95227e75
-- title:
--   Global Theory: kummer residue aeval
-- statement:
--   The Global Theory construction uses the kummer residue aeval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KummerAevalValuationDvr.lean#L7-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KummerAevalValuationDvr.lean#L7-L13

import Mathlib
import Definitions.hex_96.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerAevalValuationDvr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial IsLocalRing
open GlobalTheory

theorem GlobalTheory.kummer_residue_aeval (T V : Type) [CommRing T] [IsLocalRing T] [CommRing V] [IsLocalRing V]
    [Algebra T V] [IsLocalHom (algebraMap T V)] (γ : V) (p : T[X]) :
    residue V (aeval γ p) = aeval (residue V γ) (p.map (residue T)) := by sorry
