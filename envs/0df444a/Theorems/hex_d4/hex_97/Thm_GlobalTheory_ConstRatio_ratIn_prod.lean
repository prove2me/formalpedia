-- Prove2me | Theorems.hex_d4.hex_97.Thm_GlobalTheory_ConstRatio_ratIn_prod
-- name    : GlobalTheory.ConstRatio.ratIn_prod
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:14:56.315557+00:00
-- url     : https://prove2.me/theorems/d497518c-7661-5ab0-8b26-a0ba0cf08338
-- title:
--   Const Ratio: rat In prod
-- statement:
--   The Const Ratio construction uses the rat In prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RatInOfUnit.lean#L55-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RatInOfUnit.lean#L55-L65

import Mathlib
import Definitions.hex_59.hex_02.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_UnitCharTriangle
import Definitions.hex_62.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatInOfUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped Pointwise TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ConstRatio
open GlobalTheory.Grid GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle
variable {T L : Type} [Field L] (σ : L →+* ℂ) (t₀ : T)
variable {σ t₀}

theorem GlobalTheory.ConstRatio.ratIn_prod {ι : Type} (s : Finset ι) {f : ι → T → ℂ} (h : ∀ i ∈ s, RatIn σ t₀ (f i)) :
    RatIn σ t₀ fun t => ∏ i ∈ s, f i t := by sorry
