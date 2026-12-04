-- Prove2me | Theorems.hex_d2.hex_76.Thm_GlobalTheory_SmoothCyclic_inner_dRep
-- name    : GlobalTheory.SmoothCyclic.inner_dRep
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T16:16:07.240807+00:00
-- url     : https://prove2.me/theorems/d2763436-11bb-50a3-bc8b-f9fab826dd68
-- title:
--   Smooth Cyclic: inner d Rep
-- statement:
--   The Smooth Cyclic construction uses the inner d Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousWordTranslate.lean#L185-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousWordTranslate.lean#L185-L195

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

theorem GlobalTheory.SmoothCyclic.inner_dRep (hσ : IsURepOn (UJset ε) σ) {h w : H} (hh : h ∈ smSub ε σ) (hw : w ∈ smSub ε σ)
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ lieJ ε) : ⟪h, dRep σ X w⟫_ℂ = ⟪-dRep σ X h, w⟫_ℂ := by sorry
