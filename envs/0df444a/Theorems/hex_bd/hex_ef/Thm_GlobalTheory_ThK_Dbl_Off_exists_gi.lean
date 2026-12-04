-- Prove2me | Theorems.hex_bd.hex_ef.Thm_GlobalTheory_ThK_Dbl_Off_exists_gi
-- name    : GlobalTheory.ThK.Dbl.Off.exists_gi
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:18:11.738829+00:00
-- url     : https://prove2.me/theorems/bdef2c5d-3c92-56a5-946b-5742aaf3b651
-- title:
--   Off: exists gi
-- statement:
--   The Off construction uses the exists gi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/OffOpen.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/OffOpen.lean#L17-L23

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

theorem GlobalTheory.ThK.Dbl.Off.exists_gi {k : Type} [Field k] {n : ℕ} (A : Matrix (Fin n) (Fin n) k) : ∃ S : Matrix (Fin n) (Fin n) k, A * S * A = A := by sorry
