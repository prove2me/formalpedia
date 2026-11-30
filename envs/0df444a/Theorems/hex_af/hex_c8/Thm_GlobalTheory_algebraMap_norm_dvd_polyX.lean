-- Prove2me | Theorems.hex_af.hex_c8.Thm_GlobalTheory_algebraMap_norm_dvd_polyX
-- name    : GlobalTheory.algebraMap_norm_dvd_polyX
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:13:19.56325+00:00
-- url     : https://prove2.me/theorems/afc8eaeb-6dd6-51f8-b480-1891c0853eff
-- title:
--   Global Theory: algebra Map norm dvd poly X
-- statement:
--   The Global Theory construction uses the algebra Map norm dvd poly X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsLowDegreeCoordsModMul.lean#L6-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsLowDegreeCoordsModMul.lean#L6-L21

import Mathlib
import Definitions.hex_44.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLowDegreeCoordsModMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory

theorem GlobalTheory.algebraMap_norm_dvd_polyX {k A : Type} [Field k] [CommRing A] [Algebra k[X] A] {n : ℕ}
    (b : Module.Basis (Fin n) k[X] A) (g : A) : g ∣ algebraMap k[X] A (Algebra.norm k[X] g) := by sorry
