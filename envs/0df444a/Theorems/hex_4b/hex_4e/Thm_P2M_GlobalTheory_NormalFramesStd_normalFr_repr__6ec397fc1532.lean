-- Prove2me | Theorems.hex_4b.hex_4e.Thm_P2M_GlobalTheory_NormalFramesStd_normalFr_repr__6ec397fc1532
-- name    : P2M_GlobalTheory_NormalFramesStd_normalFr_repr__6ec397fc1532
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T14:00:28.474692+00:00
-- url     : https://prove2.me/theorems/4b4e35f4-f354-5263-beb0-9ab6df56b0ad
-- title:
--   P2 M Global Theory Normal Frames Std normal Fr repr  6ec397fc1532: P2 M Global Theory Normal Frames Std normal Fr repr  6ec397fc1532
-- statement:
--   The P2 M Global Theory Normal Frames Std normal Fr repr  6ec397fc1532 construction uses the P2 M Global Theory Normal Frames Std normal Fr repr  6ec397fc1532 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsAdaptedVectorSystemECoZCo.lean#L21-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsAdaptedVectorSystemECoZCo.lean#L21-L46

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

theorem P2M_GlobalTheory_NormalFramesStd_normalFr_repr__6ec397fc1532 (E Ev : ∀ j, ℕ → (D.sp.Y j).V) (z : ∀ j, (D.sp.Y j).V) {j : ℕ} (hj : j < D.R.m) {i : ℕ}
    (hi : i < D.R.m - 1 - j) (r : Fin (D.sp.Y j).rank) :
    (D.sp.Y j).frame.repr (normalFr D j (E j) (Ev j) (z j) i) r =
      nfScal (kap D) (fun _ => 1) j i * adaptedVector (eCo E) (eCo Ev) (zCo z) j i r := by sorry

alias «GlobalTheory».«NormalFramesStd».«normalFr_repr'» := P2M_GlobalTheory_NormalFramesStd_normalFr_repr__6ec397fc1532
