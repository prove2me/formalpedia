-- Prove2me | Theorems.hex_6d.hex_b5.Thm_GlobalTheory_ThK_Dbl_Hgt_graph_alg
-- name    : GlobalTheory.ThK.Dbl.Hgt.graph_alg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T19:22:42.805636+00:00
-- url     : https://prove2.me/theorems/6db553c3-6b38-515d-89b6-ee4c73952f30
-- title:
--   Hgt: graph alg
-- statement:
--   The Hgt construction uses the graph alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/HgtIntOf.lean#L16-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/HgtIntOf.lean#L16-L25

import Mathlib
import Definitions.hex_f5.hex_a4.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HgtExA
import Definitions.hex_9f.hex_b6.Def_Development_WeilBound_ThetaLifts_LatticeBasics_CompactBound
import Definitions.hex_d4.hex_b7.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ContinuousFlat
import Definitions.hex_39.hex_8c.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HgtIntOf
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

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
open scoped Matrix TensorProduct NNReal
open NumberField IsDedekindDomain MeasureTheory GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Doubling GlobalTheory.WeilM Hgt

theorem GlobalTheory.ThK.Dbl.Hgt.graph_alg {S ι : Type} [CommRing S] [Fintype ι] [DecidableEq ι] (c : S →+* S) {g g' t t' : Matrix ι ι S} (hg : g * g' = 1)
    (ht : t' = g' * t) (hd : g'.det * c g'.det = 1) :
    (t.det * c t.det) • g = c t'.det • (t * t'.adjugate) ∧ (t.det * c t.det) • g' = c t.det • (t' * t.adjugate) := by sorry
