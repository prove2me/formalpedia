-- Prove2me | Theorems.hex_d2.hex_53.Thm_GlobalTheory_ThK_Dbl_Ht_normFin_le
-- name    : GlobalTheory.ThK.Dbl.Ht.normFin_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:40:23.777861+00:00
-- url     : https://prove2.me/theorems/d2533174-1cfc-57e5-a8d0-d23348682333
-- title:
--   Ht: norm Fin le
-- statement:
--   The Ht construction uses the norm Fin le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/HeightGLLe.lean#L57-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/HeightGLLe.lean#L57-L64

import Definitions.hex_7a.hex_b4.Def_Development_WeilBound_ThetaLifts_LatticeBasics_OffOpenAlt
import Definitions.hex_fa.hex_ed.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HeightGLLe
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
open Matrix
open GlobalTheory.ThK.Dbl.Ht
variable {p q : Type} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
variable (F : Type) [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
omit [DecidableEq p] [DecidableEq q]

theorem GlobalTheory.ThK.Dbl.Ht.normFin_le (v : Pl F) (a : Matrix p p (Fv F v ⊗[F] E)) (b : Matrix q q (Fv F v ⊗[F] E)) :
    normFin F v (fromBlocks a 0 0 b) ≤ max (normFin F v a) (normFin F v b) := by sorry
