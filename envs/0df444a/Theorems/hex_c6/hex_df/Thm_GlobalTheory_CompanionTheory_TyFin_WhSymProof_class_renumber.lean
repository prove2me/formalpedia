-- Prove2me | Theorems.hex_c6.hex_df.Thm_GlobalTheory_CompanionTheory_TyFin_WhSymProof_class_renumber
-- name    : GlobalTheory.CompanionTheory.TyFin.WhSymProof.class_renumber
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:27:27.265171+00:00
-- url     : https://prove2.me/theorems/c6df370c-d75b-5a26-a77c-6531ff7c94b9
-- title:
--   Wh Sym Proof: class renumber
-- statement:
--   The Wh Sym Proof construction uses the class renumber property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerSymmetry.lean#L81-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerSymmetry.lean#L81-L83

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

theorem GlobalTheory.CompanionTheory.TyFin.WhSymProof.class_renumber (χ : GL κ K → ℂ) (hχ : ∀ x g, χ (x * g * x⁻¹) = χ g) (e e' : ι ≃ κ) (x : GL ι K) :
    χ (glEquiv K e x) = χ (glEquiv K e' x) := by sorry
