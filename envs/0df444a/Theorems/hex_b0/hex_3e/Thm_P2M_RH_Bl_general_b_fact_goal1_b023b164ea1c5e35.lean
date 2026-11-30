-- Prove2me | Theorems.hex_b0.hex_3e.Thm_P2M_RH_Bl_general_b_fact_goal1_b023b164ea1c5e35
-- name    : P2M_RH_Bl_general_b_fact_goal1_b023b164ea1c5e35
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:56:16.292248+00:00
-- url     : https://prove2.me/theorems/b03e2202-84a0-4a3d-8c58-1618074ebbcb
-- title:
--   P2 M RH Bl general b fact goal1 b023b164ea1c5e35: P2 M RH Bl general b fact goal1 b023b164ea1c5e35
-- statement:
--   The P2 M RH Bl general b fact goal1 b023b164ea1c5e35 construction uses the P2 M RH Bl general b fact goal1 b023b164ea1c5e35 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/CapelliComplements/GeneralBFact.lean#L8-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/CapelliComplements/GeneralBFact.lean#L8-L23

import Mathlib
import Definitions.hex_bc.hex_28.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_GeneralBFact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
open Bl Bl.general_b_fact

theorem P2M_RH_Bl_general_b_fact_goal1_b023b164ea1c5e35 {R : Type*} [CommRing R] {i N : ℕ} (A : Matrix (Fin i) (Fin N) R)
    (B : Matrix (Fin N) (Fin i) R) :
    (A * B).det = ∑ f : Fin i → Fin N, (∏ a, A a (f a)) * (B.submatrix f id).det := by sorry

alias «Bl».«general_b_fact».«goal1» := P2M_RH_Bl_general_b_fact_goal1_b023b164ea1c5e35
