-- Prove2me | Theorems.hex_9d.hex_59.Thm_GlobalTheory_ThK_Dbl_Off_det_one
-- name    : GlobalTheory.ThK.Dbl.Off.det_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T16:35:24.960891+00:00
-- url     : https://prove2.me/theorems/9d59dbb8-f0c5-5891-b024-dcc93d4c6166
-- title:
--   Off: det one
-- statement:
--   The Off construction uses the det one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/OffOpen.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/OffOpen.lean#L25-L26

import Definitions.hex_7a.hex_b4.Def_Development_WeilBound_ThetaLifts_LatticeBasics_OffOpenAlt
import Definitions.hex_41.hex_70.Def_Development_WeilBound_ThetaLifts_LatticeBasics_UnfoldB
import Definitions.hex_7e.hex_42.Def_Development_WeilBound_ThetaLifts_LatticeBasics_OffOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Matrix PositivityTheory.ThKEnd
open GlobalTheory.ThK.Dbl.Off

theorem GlobalTheory.ThK.Dbl.Off.det_one {R : Type} [CommRing R] {n : ℕ} {N Q : Matrix (Fin n) (Fin n) R} (h : Q * N = N) (h' : N * Q = 0) :
    (1 + N).det = 1 := by sorry
