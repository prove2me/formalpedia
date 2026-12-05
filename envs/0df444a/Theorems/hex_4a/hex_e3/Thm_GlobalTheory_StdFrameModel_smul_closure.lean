-- Prove2me | Theorems.hex_4a.hex_e3.Thm_GlobalTheory_StdFrameModel_smul_closure
-- name    : GlobalTheory.StdFrameModel.smul_closure
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:19:57.798543+00:00
-- url     : https://prove2.me/theorems/4ae35527-ab90-5d2a-a78b-b80af1a3f39f
-- title:
--   Std Frame Model: smul closure
-- statement:
--   The Std Frame Model construction uses the smul closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/MemStdLatticeIffIntegralCoords.lean#L115-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/MemStdLatticeIffIntegralCoords.lean#L115-L123

import Mathlib
import Definitions.hex_7f.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InstCMHostS
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_76.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsReframeVStdOfPosDef
import Definitions.hex_51.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemStdLatticeIffIntegralCoords
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField
open Formalism.IndefR Formalism.IndefR.principalLevelFrame GlobalTheory.StdFrame
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.StdFrameModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.StdFrame.instCMHostS
variable {D : D7}

theorem GlobalTheory.StdFrameModel.smul_closure {A B : Type} [CommRing A] [CommRing B] {M : ℕ} (e : B →+* A) (S : AddSubgroup (Fin M → A)) (T : Set B)
    (h : ∀ t ∈ T, ∀ w ∈ S, e t • w ∈ S) {r : B} (hr : r ∈ Subring.closure T) : ∀ w ∈ S, e r • w ∈ S := by sorry
