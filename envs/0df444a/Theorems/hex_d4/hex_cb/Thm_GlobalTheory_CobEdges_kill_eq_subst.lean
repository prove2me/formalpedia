-- Prove2me | Theorems.hex_d4.hex_cb.Thm_GlobalTheory_CobEdges_kill_eq_subst
-- name    : GlobalTheory.CobEdges.kill_eq_subst
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:31:45.743235+00:00
-- url     : https://prove2.me/theorems/d4cbffd3-bf0f-5986-8b27-b82dcc446dab
-- title:
--   Cob Edges: kill eq subst
-- statement:
--   The Cob Edges construction uses the kill eq subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffEdgesMemOfCoboundaryTwoCoeffsInIdeal.lean#L31-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffEdgesMemOfCoboundaryTwoCoeffsInIdeal.lean#L31-L35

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

theorem GlobalTheory.CobEdges.kill_eq_subst {σ τ : Type} [Finite τ] (e : σ ↪ τ) (F : MvPowerSeries τ R) :
    killCompl e F = subst (fun t => (killCompl e (X t) : MvPowerSeries σ R)) F := by sorry
