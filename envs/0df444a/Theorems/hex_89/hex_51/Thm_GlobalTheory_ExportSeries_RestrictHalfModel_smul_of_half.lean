-- Prove2me | Theorems.hex_89.hex_51.Thm_GlobalTheory_ExportSeries_RestrictHalfModel_smul_of_half
-- name    : GlobalTheory.ExportSeries.RestrictHalfModel.smul_of_half
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T13:51:47.393958+00:00
-- url     : https://prove2.me/theorems/8951db14-2a41-5cdf-abd2-f9a464593599
-- title:
--   Restrict Half Model: smul of half
-- statement:
--   The Restrict Half Model construction uses the smul of half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsPlaceModelCompRestrictToHalfLatticeIndicator.lean#L32-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsPlaceModelCompRestrictToHalfLatticeIndicator.lean#L32-L37

import Mathlib
import Definitions.hex_36.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictHalfApply
import Definitions.hex_2e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceModelCompRestrictToHalfLatticeIndicator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix GlobalTheory.ExportSeries
open Formalism.IndefR.Links (PolF)
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.ExportSeries
open GlobalTheory.ExportSeries.RestrictHalfModel
variable {D : D7} {m n : ℕ}

theorem GlobalTheory.ExportSeries.RestrictHalfModel.smul_of_half {a' b : AE D} (hab : a' * b = 0) {x : Mx D m n} (hx : IsHalf a' x) :
    b • x = 0 ∧ (a' + b) • x = x := by sorry
