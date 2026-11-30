-- Prove2me | Theorems.hex_6e.hex_1a.Thm_GlobalTheory_CompanionTheory_TyFin_WhSymProof_diagGL_conj_entry
-- name    : GlobalTheory.CompanionTheory.TyFin.WhSymProof.diagGL_conj_entry
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:27:22.662656+00:00
-- url     : https://prove2.me/theorems/6e1a474b-c78d-561a-ac9f-571b4bdf78e5
-- title:
--   Wh Sym Proof: diag GL conj entry
-- statement:
--   The Wh Sym Proof construction uses the diag GL conj entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerSymmetry.lean#L91-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerSymmetry.lean#L91-L98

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
omit [Fintype K] [DecidableEq K]

theorem GlobalTheory.CompanionTheory.TyFin.WhSymProof.diagGL_conj_entry (t : κ → Kˣ) (u : GL κ K) (i j : κ) :
    ((diagGL t * u * (diagGL t)⁻¹ : GL κ K) : Matrix κ κ K) i j =
      (t i : K) * (u : Matrix κ κ K) i j * ((t j)⁻¹ : Kˣ) := by sorry
