-- Prove2me | Theorems.hex_5a.hex_93.Thm_GlobalTheory_SmoothCyclic_dRep_lin
-- name    : GlobalTheory.SmoothCyclic.dRep_lin
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:23:10.50826+00:00
-- url     : https://prove2.me/theorems/5a9309db-4b35-58e7-89b8-8b31e9615328
-- title:
--   Smooth Cyclic: d Rep lin
-- statement:
--   The Smooth Cyclic construction uses the d Rep lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousWordTranslate.lean#L256-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousWordTranslate.lean#L256-L266

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_ff.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothVecLowKSub
import Definitions.hex_89.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousWordTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ContDiff Topology InnerProductSpace
open GlobalTheory GlobalTheory.SmoothCyclic
open Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GardingVec GlobalTheory.LowTypeRestriction
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem GlobalTheory.SmoothCyclic.dRep_lin [CompleteSpace H] [Nontrivial H] (hσ : IsURepOn (UJset ε) σ) (hirr : IsIrredOn (UJset ε) σ)
    {w : H} (hw : w ∈ smSub ε σ) {X Y : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ lieJ ε)
    (hY : Y ∈ lieJ ε) (a b : ℝ) : dRep σ (a • X + b • Y) w = a • dRep σ X w + b • dRep σ Y w := by sorry
