-- Prove2me | Theorems.hex_91.hex_34.Thm_P2M_GlobalTheory_NormalFramesStd_normalFr_zero_repr__880512114212
-- name    : P2M_GlobalTheory_NormalFramesStd_normalFr_zero_repr__880512114212
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:03:03.643402+00:00
-- url     : https://prove2.me/theorems/91347484-66b4-5a3d-89fc-8c1c8cf087b3
-- title:
--   P2 M Global Theory Normal Frames Std normal Fr zero repr  880512114212: P2 M Global Theory Normal Frames Std normal Fr zero repr  880512114212
-- statement:
--   The P2 M Global Theory Normal Frames Std normal Fr zero repr  880512114212 construction uses the P2 M Global Theory Normal Frames Std normal Fr zero repr  880512114212 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsAdaptedVectorSystemECoZCo.lean#L48-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsAdaptedVectorSystemECoZCo.lean#L48-L65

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

theorem P2M_GlobalTheory_NormalFramesStd_normalFr_zero_repr__880512114212 (E Ev : ∀ j, ℕ → (D.sp.Y j).V) (z : ∀ j, (D.sp.Y j).V)
    (hE0 : ∀ i (hi : i < D.R.rS), E 0 i = D.sp.hypE ⟨i, hi⟩ ∧ Ev 0 i = D.sp.hypF ⟨i, hi⟩) (hz0 : z 0 = D.sp.zm)
    {i : ℕ} (hi : i < D.R.m - 1) :
    ⇑((D.sp.Y 0).frame.repr (normalFr D 0 (E 0) (Ev 0) (z 0) i)) = frame0 (D := D) i := by sorry

alias «GlobalTheory».«NormalFramesStd».«normalFr_zero_repr'» := P2M_GlobalTheory_NormalFramesStd_normalFr_zero_repr__880512114212
