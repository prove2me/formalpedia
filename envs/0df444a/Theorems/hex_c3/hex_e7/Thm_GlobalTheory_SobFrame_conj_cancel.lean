-- Prove2me | Theorems.hex_c3.hex_e7.Thm_GlobalTheory_SobFrame_conj_cancel
-- name    : GlobalTheory.SobFrame.conj_cancel
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:34:17.415575+00:00
-- url     : https://prove2.me/theorems/c3e71345-67a5-5d0d-acca-e850c2536053
-- title:
--   Sob Frame: conj cancel
-- statement:
--   The Sob Frame construction uses the conj cancel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SobolevContinuousModelRepOfSobolevBound.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SobolevContinuousModelRepOfSobolevBound.lean#L16-L19

import Mathlib
import Definitions.hex_d1.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_KTypeExtension
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_13.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfInnerSmooth
import Definitions.hex_cb.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SobolevContinuousModelRepOfSobolevBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SobFrame
variable {n : ℕ} {P : Matrix (Fin n) (Fin n) ℂ}

theorem GlobalTheory.SobFrame.conj_cancel (hP : IsUnit P) (g : Matrix (Fin n) (Fin n) ℂ) : P * (P⁻¹ * g * P) * P⁻¹ = g := by sorry
