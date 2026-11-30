-- Prove2me | Theorems.hex_5e.hex_d5.Thm_GlobalTheory_Grow_RapidDec_of_le
-- name    : GlobalTheory.Grow.RapidDec.of_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:22:40.340396+00:00
-- url     : https://prove2.me/theorems/5ed52dae-abbd-5d7c-8725-c195499c8f8d
-- title:
--   Rapid Dec: of le
-- statement:
--   The Rapid Dec construction uses the of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/ExistsHeightLeTwoMulQuotHeight.lean#L522-L525
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/ExistsHeightLeTwoMulQuotHeight.lean#L522-L525

import Mathlib
import Definitions.hex_bb.hex_5f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedSmooth
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Definitions.hex_ce.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_QuotIntegrableIffCutoff
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Grow
open scoped TensorProduct NNReal ENNReal Topology
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (V W : HSp D)
variable {X : Type} [NormedAddCommGroup X]
variable {V W}
variable (V)
variable {V}

theorem GlobalTheory.Grow.RapidDec.of_le {Y : Type} [NormedAddCommGroup Y] {Φ : GA D V → X} {Ψ : GA D V → Y} (h : RapidDec V Φ)
    (hl : ∀ γ ∈ GQ V, ∀ g, Ψ (γ * g) = Ψ g) (hc : Continuous Ψ) (hle : ∀ g, ‖Ψ g‖ ≤ ‖Φ g‖) : RapidDec V Ψ := by sorry
