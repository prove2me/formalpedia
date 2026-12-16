-- Prove2me | Theorems.hex_6e.hex_05.Thm_GlobalTheory_RowKFix_Tens_keep_pair
-- name    : GlobalTheory.RowKFix.Tens.keep_pair
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:03:27.767145+00:00
-- url     : https://prove2.me/theorems/6e05175e-d69d-58a6-aa8a-24c223e18a39
-- title:
--   Tens: keep pair
-- statement:
--   The Tens construction uses the keep pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeilRepPairFixesFlippedTensorSum.lean#L51-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeilRepPairFixesFlippedTensorSum.lean#L51-L68

import Mathlib
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsRealFam
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_36.hex_38.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MovY
import Definitions.hex_10.hex_89.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteReproducingOfSubmodule
import Definitions.hex_49.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VecOfEqIntertwiner
import Definitions.hex_2e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepPairFixesFlippedTensorSum
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.RowUnf GlobalTheory.RowChain GlobalTheory.SeeSaw GlobalTheory.RowVal GlobalTheory.RowReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.RowKFix GlobalTheory.RowKFix.Tens
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}

theorem GlobalTheory.RowKFix.Tens.keep_pair {i : ℕ} (hi : i < D.R.m) (a : GA D (G.V (.grid D.R.m i))) (b : GA D (G.V (.grid D.R.m (i + 1))))
    (ha : Lev.finE (G.V (.grid D.R.m i)) a ∈ G.levMax (.grid D.R.m i)) (hb : Lev.finE (G.V (.grid D.R.m (i + 1))) b ∈ G.levMax (.grid D.R.m (i + 1)))
    (u : WO (G.V (.grid D.R.m i)) (G.V (.grid D.R.m (i + 1)))) :
    u ∈ latO _ _ (G.Λ (.grid D.R.m i) : Set _) (G.Λ (.grid D.R.m (i + 1)) : Set _) (fun _ => True) ↔
      actO _ _ a b u ∈ latO _ _ (G.Λ (.grid D.R.m i) : Set _) (G.Λ (.grid D.R.m (i + 1)) : Set _) (fun _ => True) := by sorry
