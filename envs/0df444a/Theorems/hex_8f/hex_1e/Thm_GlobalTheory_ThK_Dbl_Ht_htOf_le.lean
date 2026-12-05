-- Prove2me | Theorems.hex_8f.hex_1e.Thm_GlobalTheory_ThK_Dbl_Ht_htOf_le
-- name    : GlobalTheory.ThK.Dbl.Ht.htOf_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:40:58.489657+00:00
-- url     : https://prove2.me/theorems/8f1e4e9d-9bd7-56a4-924d-bed4c24e72a9
-- title:
--   Ht: ht Of le
-- statement:
--   The Ht construction uses the ht Of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/HeightGLLe.lean#L16-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/HeightGLLe.lean#L16-L30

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

theorem GlobalTheory.ThK.Dbl.Ht.htOf_le {R : Type} [CommRing R] {N₁ : Matrix p p R → ℝ≥0} {N₂ : Matrix q q R → ℝ≥0}
    {N : Matrix (p ⊕ q) (p ⊕ q) R → ℝ≥0} (hN : ∀ a b, N (fromBlocks a 0 0 b) ≤ max (N₁ a) (N₂ b))
    {X : GL (p ⊕ q) R} {x : GL p R} {y : GL q R} (h1 : X.1 = fromBlocks x.1 0 0 y.1) :
    htOf N X ≤ htOf N₁ x * htOf N₂ y := by sorry
