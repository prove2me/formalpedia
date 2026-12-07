-- Prove2me | Theorems.hex_6b.hex_ae.Thm_GlobalTheory_ThK_Dbl_dgU_cont
-- name    : GlobalTheory.ThK.Dbl.dgU_cont
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:38:55.611771+00:00
-- url     : https://prove2.me/theorems/6bae2121-b360-5944-b420-71823acf85aa
-- title:
--   Dbl: dg U cont
-- statement:
--   The Dbl construction uses the dg U cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/RatEquiv.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/RatEquiv.lean#L33-L35

import Definitions.hex_5c.hex_60.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ThetaBox
import Definitions.hex_82.hex_aa.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BoxSecX
import Definitions.hex_a6.hex_d2.Def_Development_WeilBound_ThetaLifts_LatticeBasics_RatEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (c : A →ₐ[R] A) {β : Type} [Fintype β] [DecidableEq β]

theorem GlobalTheory.ThK.Dbl.dgU_cont [TopologicalSpace A] (J : Matrix β β A) : Continuous (dgU c J) := by sorry
