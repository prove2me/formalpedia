-- Prove2me | Theorems.hex_bb.hex_43.Thm_GlobalTheory_CobEdges_killCompl_powerSeriesEvalTwoGroups
-- name    : GlobalTheory.CobEdges.killCompl_powerSeriesEvalTwoGroups
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:01:37.251875+00:00
-- url     : https://prove2.me/theorems/bb4331cd-7a94-5d89-967f-f2696a02b549
-- title:
--   Cob Edges: kill Compl power Series Eval Two Groups
-- statement:
--   The Cob Edges construction uses the kill Compl power Series Eval Two Groups property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffEdgesMemOfCoboundaryTwoCoeffsInIdeal.lean#L46-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffEdgesMemOfCoboundaryTwoCoeffsInIdeal.lean#L46-L54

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
variable {d : ℕ} {τ : Type}

theorem GlobalTheory.CobEdges.killCompl_powerSeriesEvalTwoGroups {σ : Type} [Finite τ] (e : σ ↪ τ) (c : MvPowerSeries (Fin d ⊕ Fin d) R)
    {u v : Fin d → MvPowerSeries τ R} (hu : ∀ i, constantCoeff (u i) = 0)
    (hv : ∀ i, constantCoeff (v i) = 0) :
    killCompl e (at2 c u v) = at2 c (fun i => killCompl e (u i)) (fun i => killCompl e (v i)) := by sorry
