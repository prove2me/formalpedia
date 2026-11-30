-- Prove2me | Theorems.hex_8b.hex_17.Thm_GlobalTheory_CsaCharpoly_natDegree_minpoly_le_one_tmul
-- name    : GlobalTheory.CsaCharpoly.natDegree_minpoly_le_one_tmul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:17:29.306837+00:00
-- url     : https://prove2.me/theorems/8b17868c-e462-5904-828f-6e33b8f10d56
-- title:
--   Csa Charpoly: nat Degree minpoly le one tmul
-- statement:
--   The Csa Charpoly construction uses the nat Degree minpoly le one tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharpolyAlgHomEqMapMinpoly.lean#L21-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharpolyAlgHomEqMapMinpoly.lean#L21-L40

import Mathlib
import Definitions.hex_ae.hex_a2.Def_GroundTheory_Brauer_TensorSimple
import Definitions.hex_d9.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyAlgHomEqMapMinpoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.CsaCharpoly
open Polynomial

theorem GlobalTheory.CsaCharpoly.natDegree_minpoly_le_one_tmul {F A : Type} [Field F] [Ring A] [Algebra F A] (K : Type)
    [Field K] [Algebra F K] (g : A) (hK : IsIntegral K ((1 : K) ⊗ₜ[F] g)) :
    (minpoly F g).natDegree ≤ (minpoly K ((1 : K) ⊗ₜ[F] g)).natDegree := by sorry
