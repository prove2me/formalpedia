-- Prove2me | Theorems.hex_6c.hex_f4.Thm_GlobalTheory_CompanionTheory_TyFin_WhSymProof_patChar_glEquiv
-- name    : GlobalTheory.CompanionTheory.TyFin.WhSymProof.patChar_glEquiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:27:29.889187+00:00
-- url     : https://prove2.me/theorems/6cf44152-2fd0-573f-af9d-b03bc9c7857c
-- title:
--   Wh Sym Proof: pat Char gl Equiv
-- statement:
--   The Wh Sym Proof construction uses the pat Char gl Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerSymmetry.lean#L56-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerSymmetry.lean#L56-L64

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

theorem GlobalTheory.CompanionTheory.TyFin.WhSymProof.patChar_glEquiv (E : κ → κ → K) (ψ₀ : AddChar K ℂ) (e : ι ≃ κ) (x : GL ι K) :
    patChar E ψ₀ (glEquiv K e x) = patChar (fun i j => E (e i) (e j)) ψ₀ x := by sorry
