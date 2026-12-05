-- Prove2me | Theorems.hex_ae.hex_4f.Thm_GlobalTheory_ThK_Dbl_Box_exists_D_fin
-- name    : GlobalTheory.ThK.Dbl.Box.exists_D_fin
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:23:27.386238+00:00
-- url     : https://prove2.me/theorems/ae4f1cb9-132a-56d5-bd7b-85b74222800c
-- title:
--   Box: exists D fin
-- statement:
--   The Box construction uses the exists D fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/BoxFinB.lean#L177-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/BoxFinB.lean#L177-L189

import Mathlib
import Definitions.hex_93.hex_b2.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BoxFinA
import Definitions.hex_17.hex_fa.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BoxFinB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Box
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl.Dense
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] {ψ : AddChar (AF F) ℂ}
variable {T : Module.End ℂ ((κ → AF F) → ℂ)} {g : (κ → AF F) × (κ → AF F) → (κ → AF F) × (κ → AF F)}

theorem GlobalTheory.ThK.Dbl.Box.exists_D_fin (N : Submodule ℂ ((κ → AF F) → ℂ)) [FiniteDimensional ℂ N] (hN : N ≤ schA F κ) :
    ∃ N' : Submodule ℂ ((κ → AF F) → ℂ), FiniteDimensional ℂ N' ∧ ∀ a L, ∀ Φ ∈ N, DP a L Φ ∈ N' := by sorry
