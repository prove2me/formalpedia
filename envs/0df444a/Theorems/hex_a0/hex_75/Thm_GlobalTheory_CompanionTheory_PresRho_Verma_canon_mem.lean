-- Prove2me | Theorems.hex_a0.hex_75.Thm_GlobalTheory_CompanionTheory_PresRho_Verma_canon_mem
-- name    : GlobalTheory.CompanionTheory.PresRho.Verma.canon_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:06:30.052303+00:00
-- url     : https://prove2.me/theorems/a075b3fb-27b4-5ec0-9e23-addde2fb2412
-- title:
--   Verma: canon mem
-- statement:
--   The Verma construction uses the canon mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeightVectorMemLowSpanSupVerma.lean#L67-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeightVectorMemLowSpanSupVerma.lean#L67-L84

import Mathlib
import Definitions.hex_59.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActEqZeroOfMem
import Definitions.hex_4e.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightVectorMemLowSpanSupVerma
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory.Automorphic.HarishChandra
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PresRho
variable {n : ℕ}
open GlobalTheory.CompanionTheory.PresRho.Verma

theorem GlobalTheory.CompanionTheory.PresRho.Verma.canon_mem {μ : Fin n → ℤ} {m : Fin n × Fin n →₀ ℕ} (hw : wt m = μ) :
    canon m ∈ lowSpanW μ ⊔ vermaIdeal (rhoVec n) := by sorry
