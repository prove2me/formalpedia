-- Prove2me | Theorems.hex_7e.hex_2f.Thm_GlobalTheory_TwInputs_HeckePinRead_isDeltaInv_uD
-- name    : GlobalTheory.TwInputs.HeckePinRead.isDeltaInv_uD
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:26:46.845902+00:00
-- url     : https://prove2.me/theorems/7e2f6b50-ce70-5f3f-b571-26d26431bfe6
-- title:
--   Hecke Pin Read: is Delta Inv u D
-- statement:
--   The Hecke Pin Read construction uses the is Delta Inv u D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HeckeReadOfDeltaFrob.lean#L91-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HeckeReadOfDeltaFrob.lean#L91-L108

import Mathlib
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_86.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoFormsOff
import Definitions.hex_fe.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeReadOfReadsExist
import Definitions.hex_91.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMemDecIsFrob
import Definitions.hex_cd.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeReadOfDeltaFrob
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
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.TwInputs GlobalTheory.TwInputs.HeckePinRead
variable {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 I0 T : Type}

theorem GlobalTheory.TwInputs.HeckePinRead.isDeltaInv_uD {D : D7} {A3 : FamIn3 D.what₂.LL Γ Pl0 I0 (List ℕ) T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks]
    [Algebra Ks D.what₂.LL] {Rl : RealDat3 D A3 Ks} {cG : G0 Rl.Pg D.R.r ≃* G0g D.nd} {ρ : Setup D.ntw} (hρ : ρ.Good)
    (hpin : RealPin Rl cG ρ) : IsDeltaInv ρ (uD D) := by sorry
