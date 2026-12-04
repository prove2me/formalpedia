-- Prove2me | Theorems.hex_af.hex_c0.Thm_GlobalTheory_JetScale_blockAct_diag
-- name    : GlobalTheory.JetScale.blockAct_diag
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:09:52.556491+00:00
-- url     : https://prove2.me/theorems/afc0f8e5-ab13-5ede-b4ca-dda01d84778d
-- title:
--   Jet Scale: block Act diag
-- statement:
--   The Jet Scale construction uses the block Act diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaJetMapWeightedTableScale.lean#L55-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaJetMapWeightedTableScale.lean#L55-L59

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_d3.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaJetMapWeightedTableScale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Ker MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.JetScale
variable {ι : Type} [Fintype ι] {a b : ℕ}

theorem GlobalTheory.JetScale.blockAct_diag (c : ι → ℂ) :
    Formalism.GradedWeylDivisibility.blockAct ℂ (n := b) (fun τ => Matrix.diagonal fun _ : Fin b => c τ) = scaleVar (fun v : ι × Fin b × Fin b => c v.1) := by sorry
