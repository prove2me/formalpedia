-- Prove2me | Theorems.hex_a6.hex_ae.Thm_GlobalTheory_SmoothCyclic_translate_mem
-- name    : GlobalTheory.SmoothCyclic.translate_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T11:55:27.380605+00:00
-- url     : https://prove2.me/theorems/a6aed77d-3f27-59be-823b-dd51c6da39b6
-- title:
--   Smooth Cyclic: translate mem
-- statement:
--   The Smooth Cyclic construction uses the translate mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousWordTranslate.lean#L132-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousWordTranslate.lean#L132-L141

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

theorem GlobalTheory.SmoothCyclic.translate_mem (hσ : IsURepOn (UJset ε) σ) {w : H} (hw : w ∈ smSub ε σ) {g : Matrix (Fin n) (Fin n) ℂ}
    (hg : g ∈ UJset ε) : σ g w ∈ smSub ε σ := by sorry
