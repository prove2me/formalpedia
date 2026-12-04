-- Prove2me | Theorems.hex_a9.hex_63.Thm_GlobalTheory_CompanionTheory_ModelS_gelfVal_perm
-- name    : GlobalTheory.CompanionTheory.ModelS.gelfVal_perm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T13:23:22.474229+00:00
-- url     : https://prove2.me/theorems/a963176f-cb8f-5d1b-bfff-d5fd809bd112
-- title:
--   Model S: gelf Val perm
-- statement:
--   The Model S construction uses the gelf Val perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandValuePermInvariant.lean#L5-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandValuePermInvariant.lean#L5-L8

import Mathlib
import Definitions.hex_12.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_7f.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjGelfValOfIsHerm
import Definitions.hex_a7.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandValuePermInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem GlobalTheory.CompanionTheory.ModelS.gelfVal_perm :
    ∀ (n : ℕ) (χ : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) (k : ℕ),
      GlobalTheory.Dec.gelfVal (fun a => χ (σ a)) k = GlobalTheory.Dec.gelfVal χ k := by sorry
