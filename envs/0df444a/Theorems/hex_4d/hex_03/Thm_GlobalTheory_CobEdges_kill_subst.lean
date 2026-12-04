-- Prove2me | Theorems.hex_4d.hex_03.Thm_GlobalTheory_CobEdges_kill_subst
-- name    : GlobalTheory.CobEdges.kill_subst
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:31:40.405147+00:00
-- url     : https://prove2.me/theorems/4d033514-521f-5e4c-9b8a-b0eb4b909695
-- title:
--   Cob Edges: kill subst
-- statement:
--   The Cob Edges construction uses the kill subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffEdgesMemOfCoboundaryTwoCoeffsInIdeal.lean#L21-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffEdgesMemOfCoboundaryTwoCoeffsInIdeal.lean#L21-L29

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_22.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffEdgesMemOfCoboundaryTwoCoeffsInIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog
open GlobalTheory GlobalTheory.CobEdges
variable {R : Type} [CommRing R]

theorem GlobalTheory.CobEdges.kill_subst {σ τ υ : Type} [Finite υ] (e : σ ↪ τ) {a : υ → MvPowerSeries τ R}
    (ha : ∀ s, constantCoeff (a s) = 0) (H : MvPowerSeries υ R) :
    killCompl e (subst a H) = subst (fun k => killCompl e (a k)) H := by sorry
