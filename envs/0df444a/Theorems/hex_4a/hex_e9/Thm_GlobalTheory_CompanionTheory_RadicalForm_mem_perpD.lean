-- Prove2me | Theorems.hex_4a.hex_e9.Thm_GlobalTheory_CompanionTheory_RadicalForm_mem_perpD
-- name    : GlobalTheory.CompanionTheory.RadicalForm.mem_perpD
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:10:34.518348+00:00
-- url     : https://prove2.me/theorems/4ae90ff8-24c3-52e0-bff9-fe68510c3f8e
-- title:
--   Radical Form: mem perp D
-- statement:
--   The Radical Form construction uses the mem perp D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RadicalSubspaceFacts.lean#L35-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RadicalSubspaceFacts.lean#L35-L48

import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_c2.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RadicalSubspaceFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RadicalForm
variable {K : Type} [Field K] {n : ℕ}

theorem GlobalTheory.CompanionTheory.RadicalForm.mem_perpD (σ : K →+* K) (d : GL (Fin n) K) (W : Submodule K (Fin n → K)) (v : Fin n → K) :
    v ∈ perpD σ d W ↔ ∀ x ∈ W, form σ (d⁻¹).val x v = 0 := by sorry
