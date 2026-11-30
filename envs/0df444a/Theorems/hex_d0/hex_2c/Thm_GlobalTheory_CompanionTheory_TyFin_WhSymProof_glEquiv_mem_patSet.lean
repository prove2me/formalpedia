-- Prove2me | Theorems.hex_d0.hex_2c.Thm_GlobalTheory_CompanionTheory_TyFin_WhSymProof_glEquiv_mem_patSet
-- name    : GlobalTheory.CompanionTheory.TyFin.WhSymProof.glEquiv_mem_patSet
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:27:22.842225+00:00
-- url     : https://prove2.me/theorems/d02ca771-1757-513a-a06e-3e6ced5fd880
-- title:
--   Wh Sym Proof: gl Equiv mem pat Set
-- statement:
--   The Wh Sym Proof construction uses the gl Equiv mem pat Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerSymmetry.lean#L42-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerSymmetry.lean#L42-L54

import Mathlib
import Definitions.hex_d8.hex_35.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_SupportExistsAll
import Definitions.hex_c1.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasLabelTransportEquiv
import Definitions.hex_fd.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSymmetry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Ty.Fin
open Formalism.IrreducibleCountingLemmas.TYPES hiding zIdem IsCuspidal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TyFin GlobalTheory.CompanionTheory.TyFin.WhSymProof
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem GlobalTheory.CompanionTheory.TyFin.WhSymProof.glEquiv_mem_patSet (Φ : κ → κ → Prop) (e : ι ≃ κ) (x : GL ι K) :
    glEquiv K e x ∈ patSet K Φ ↔ x ∈ patSet K (fun i j => Φ (e i) (e j)) := by sorry
