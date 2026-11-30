-- Prove2me | Theorems.hex_4d.hex_f0.Thm_GlobalTheory_AdelicLatMove_pure_mem_hatL
-- name    : GlobalTheory.AdelicLatMove.pure_mem_hatL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:29:58.460922+00:00
-- url     : https://prove2.me/theorems/4df09e9b-c047-5a5b-8307-1edbbb7932a3
-- title:
--   Adelic Lat Move: pure mem hat L
-- statement:
--   The Adelic Lat Move construction uses the pure mem hat L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/MemLatOIffExistsActO.lean#L113-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/MemLatOIffExistsActO.lean#L113-L124

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.AdelicLatMove
variable {D : D7}

theorem GlobalTheory.AdelicLatMove.pure_mem_hatL {n : ℕ} (Λ : Submodule (𝓞 D.host.E) (Fin n → D.host.E)) (α : Af D.host.F)
    (hα : α ∈ Formalism.UG.intAd D.host.F) (x : Fin n → D.host.E) (hx : x ∈ Λ) :
    (fun i => x i ⊗ₜ[D.host.F] α) ∈ Formalism.L2.Herm.hatL (F := D.host.F) Λ := by sorry
