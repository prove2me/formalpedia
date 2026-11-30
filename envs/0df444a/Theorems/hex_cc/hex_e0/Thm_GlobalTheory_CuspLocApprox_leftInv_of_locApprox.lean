-- Prove2me | Theorems.hex_cc.hex_e0.Thm_GlobalTheory_CuspLocApprox_leftInv_of_locApprox
-- name    : GlobalTheory.CuspLocApprox.leftInv_of_locApprox
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:38:22.534793+00:00
-- url     : https://prove2.me/theorems/cce03585-76e4-5a61-9cf5-d7e9a801f3bf
-- title:
--   Cusp Loc Approx: left Inv of loc Approx
-- statement:
--   The Cusp Loc Approx construction uses the left Inv of loc Approx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegralEqZeroOfForallApprox.lean#L36-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegralEqZeroOfForallApprox.lean#L36-L46

import Mathlib
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_a4.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralEqZeroOfForallApprox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta MeasureTheory NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CuspLocApprox
variable {D : D7} {V : HSp D}

theorem GlobalTheory.CuspLocApprox.leftInv_of_locApprox {f : GA D V → ℂ} (h : LocApprox V f) : ∀ γ ∈ GQ V, ∀ g, f (γ * g) = f g := by sorry
