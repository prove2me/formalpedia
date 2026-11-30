-- Prove2me | Theorems.hex_a1.hex_4c.Thm_GlobalTheory_CompanionTheory_RadicalForm_entry_mulVec
-- name    : GlobalTheory.CompanionTheory.RadicalForm.entry_mulVec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:10:26.059149+00:00
-- url     : https://prove2.me/theorems/a14c82db-e40e-5079-b62e-929feb30cfe0
-- title:
--   Radical Form: entry mul Vec
-- statement:
--   The Radical Form construction uses the entry mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RadicalSubspaceFacts.lean#L64-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RadicalSubspaceFacts.lean#L64-L68

import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_c2.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RadicalSubspaceFacts
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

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

theorem GlobalTheory.CompanionTheory.RadicalForm.entry_mulVec {κ κ' : Type} [Fintype κ] [Fintype κ'] (σ : K →+* K)
    (D : Matrix (Fin n) (Fin n) K) (M : Matrix (Fin n) κ K) (N : Matrix (Fin n) κ' K)
    (c : κ' → K) (i) :
    (((M.map σ)ᵀ * D * N) *ᵥ c) i = form σ D (fun k => M k i) (N *ᵥ c) := by sorry
