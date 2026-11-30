-- Prove2me | Theorems.hex_84.hex_8c.Thm_GlobalTheory_CompanionTheory_CentralDom_stdBlocks_ne
-- name    : GlobalTheory.CompanionTheory.CentralDom.stdBlocks_ne
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:15:48.373632+00:00
-- url     : https://prove2.me/theorems/848c7456-ff71-5510-a742-c8aef48cbde2
-- title:
--   Central Dom: std Blocks ne
-- statement:
--   The Central Dom construction uses the std Blocks ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CentralStrictlyDominantExists.lean#L162-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CentralStrictlyDominantExists.lean#L162-L164

import Mathlib
import Definitions.hex_fd.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_StrictDominanceCasselman_IsStrictlyDominant
import Definitions.hex_53.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformizerPowTendstoZero
import Definitions.hex_7d.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentralStrictlyDominantExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel PositivityTheory.Lbc Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CentralDom
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {N : ℕ}
variable {h : ℕ}

theorem GlobalTheory.CompanionTheory.CentralDom.stdBlocks_ne (d : Fin h → ℕ) (hd : ∑ a, d a = N) {a b : Fin h} (i : Fin (d a)) (j : Fin (d b))
    (hab : (⟨a, i⟩ : Σ a, Fin (d a)) ≠ ⟨b, j⟩) : stdBlocks d hd ⟨a, i⟩ ≠ stdBlocks d hd ⟨b, j⟩ := by sorry
