-- Prove2me | Theorems.hex_5c.hex_9c.Thm_GlobalTheory_SeriesInstall_latI_eq
-- name    : GlobalTheory.SeriesInstall.latI_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:56:53.362942+00:00
-- url     : https://prove2.me/theorems/5c9c265f-167f-5bee-8e63-d7ac09c09e37
-- title:
--   Series Install: lat I eq
-- statement:
--   The Series Install construction uses the lat I eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTieWithSeries.lean#L43-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTieWithSeries.lean#L43-L45

import Mathlib
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_86.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoFormsOff
import Definitions.hex_2c.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FiniteDimensionalSpan
import Definitions.hex_07.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTieWithSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2 Formalism.L2.Host Formalism.L2.DIV Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.TwInputs GlobalTheory.SeriesTie NumberField IsDedekindDomain Polynomial
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx V0 Fm0)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.SeriesInstall
variable {D : D7} {ρ : Setup D.ntw}

theorem GlobalTheory.SeriesInstall.latI_eq (rdV : RdV D ρ) {i} (j : Fin D.R.m) {b k Q ψ} (h : TwOK i k Q ψ) :
    latI rdV i ((j : ℕ) + 1) b k Q ψ = (Via.lat (ρ.mt i j b k Q ψ)).comap (rdVLin rdV i j b k Q ψ) := by sorry
