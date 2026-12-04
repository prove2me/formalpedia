-- Prove2me | Theorems.hex_c8.hex_b8.Thm_GlobalTheory_NormalFramesStd_isAdaptedVectorSystem_eCo_zCo
-- name    : GlobalTheory.NormalFramesStd.isAdaptedVectorSystem_eCo_zCo
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T14:00:54.394596+00:00
-- url     : https://prove2.me/theorems/c8b84bd2-68dd-5a8b-8f12-e78cd6cdf9ef
-- title:
--   Normal Frames Std: is Adapted Vector System e Co z Co
-- statement:
--   The Normal Frames Std construction uses the is Adapted Vector System e Co z Co property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsAdaptedVectorSystemECoZCo.lean#L67-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsAdaptedVectorSystemECoZCo.lean#L67-L92

import Mathlib
import Definitions.hex_1a.hex_57.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_NormalFrameClauses
import Definitions.hex_22.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ChainMatrices
import Definitions.hex_f3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FramesExistG2OfStandardLattices
import Definitions.hex_28.hex_27.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsAdaptedVectorSystemECoZCo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mi Formalism.IndefR.Seed.Frm IsDedekindDomain NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.NormalFramesStd
open GlobalTheory.IndefiniteRowSideFullHecke.ChainMatrices GlobalTheory.StdFrames GlobalTheory.NormalFramesLevels
variable {D : D7}

theorem GlobalTheory.NormalFramesStd.isAdaptedVectorSystem_eCo_zCo (E Ev : ∀ j, ℕ → (D.sp.Y j).V) (z : ∀ j, (D.sp.Y j).V)
    (hAux : ∀ j, j < D.R.m → IsAuxiliaryHeckeCharacter D j (E j) (Ev j) (z j)) : IsAdaptedVectorSystem (eCo E) (eCo Ev) (zCo z) := by sorry
