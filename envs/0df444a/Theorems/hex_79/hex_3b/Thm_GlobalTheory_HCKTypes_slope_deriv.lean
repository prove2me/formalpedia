-- Prove2me | Theorems.hex_79.hex_3b.Thm_GlobalTheory_HCKTypes_slope_deriv
-- name    : GlobalTheory.HCKTypes.slope_deriv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T02:01:07.612113+00:00
-- url     : https://prove2.me/theorems/793b6654-7e68-56cc-b59e-337f7b6737f4
-- title:
--   HCKTypes: slope deriv
-- statement:
--   The HCKTypes construction uses the slope deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPolyMaximalCompactCasimirKillsKType.lean#L22-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPolyMaximalCompactCasimirKillsKType.lean#L22-L34

import Mathlib
import Definitions.hex_36.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasKOp
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_47.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolyMaximalCompactCasimirKillsKType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.HCF GlobalTheory.CuspQuot GlobalTheory.HCAlpha MeasureTheory
open scoped ContDiff
noncomputable section
open Filter Topology
open scoped Matrix
open GlobalTheory GlobalTheory.HCKTypes

theorem GlobalTheory.HCKTypes.slope_deriv {K : Type} (V : Submodule ℂ (K → ℂ)) [FiniteDimensional ℂ V] (F : ℝ → K → ℂ)
    (hF : ∀ t, F t ∈ V) (D : K → ℂ) (hD : ∀ x, HasDerivAt (fun t => F t x) (D x) 0) (hDV : D ∈ V)
    (β : V →ₗ[ℂ] ℂ) : HasDerivAt (fun t => β ⟨F t, hF t⟩) (β ⟨D, hDV⟩) 0 := by sorry
