-- Prove2me | Theorems.hex_67.hex_ab.Thm_GlobalTheory_LKCx_psi_linearIndependent_real
-- name    : GlobalTheory.LKCx.psi_linearIndependent_real
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:30:48.222787+00:00
-- url     : https://prove2.me/theorems/67ab1233-ae0d-52fd-9f71-959fbdde869a
-- title:
--   LKCx: psi linear Independent real
-- statement:
--   The LKCx construction uses the psi linear Independent real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericIntersectionEqualsPointsIntegral.lean#L120-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericIntersectionEqualsPointsIntegral.lean#L120-L132

import Mathlib
import Definitions.hex_5b.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinpolyIrreducibleNatDegreeOfRankOne
import Definitions.hex_ae.hex_a2.Def_GroundTheory_Brauer_TensorSimple
import Definitions.hex_0b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericIntersectionEqualsPointsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.LKCx
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.LKCx.psi_linearIndependent_real : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (k : ℕ) (e : Fin k → G.C),
    LinearIndependent ℚ e → LinearIndependent ℝ (fun j => (fun w i l => G.psi w (e j) i l :
      InfinitePlace G.F → Fin G.n → Fin G.n → ℂ)) := by sorry
