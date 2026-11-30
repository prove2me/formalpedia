-- Prove2me | Theorems.hex_a3.hex_78.Thm_GlobalTheory_CompanionTheory_CentralDom_leviEmb_zLevi
-- name    : GlobalTheory.CompanionTheory.CentralDom.leviEmb_zLevi
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:15:19.260934+00:00
-- url     : https://prove2.me/theorems/a378e87e-6eeb-5d36-825d-ce8d6977f141
-- title:
--   Central Dom: levi Emb z Levi
-- statement:
--   The Central Dom construction uses the levi Emb z Levi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CentralStrictlyDominantExists.lean#L166-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CentralStrictlyDominantExists.lean#L166-L183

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

theorem GlobalTheory.CompanionTheory.CentralDom.leviEmb_zLevi (d : Fin h → ℕ) (hd : ∑ a, d a = N) (w : Fin h → ℤ) :
    leviEmb k (stdBlocks d hd) (zLevi d w) =
      Zls.diagPow k N (fun i => w (blk (stdBlocks d hd) i)) := by sorry
