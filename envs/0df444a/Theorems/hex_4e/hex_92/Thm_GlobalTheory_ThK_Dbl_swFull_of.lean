-- Prove2me | Theorems.hex_4e.hex_92.Thm_GlobalTheory_ThK_Dbl_swFull_of
-- name    : GlobalTheory.ThK.Dbl.swFull_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:26:44.765151+00:00
-- url     : https://prove2.me/theorems/4e921f78-7768-57aa-894c-ce6f80668cd0
-- title:
--   Dbl: sw Full of
-- statement:
--   The Dbl construction uses the sw Full of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/SWFull.lean#L105-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/SWFull.lean#L105-L111

import Definitions.hex_c2.hex_bf.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PairsStable
import Definitions.hex_1a.hex_d7.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SWFull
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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}

theorem GlobalTheory.ThK.Dbl.swFull_of (h1 : SWAniso) (h2 : EisContinues) (h3 : BoxSec) : SWFull := by sorry
