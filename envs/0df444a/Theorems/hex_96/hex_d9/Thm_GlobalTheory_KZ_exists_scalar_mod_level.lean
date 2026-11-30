-- Prove2me | Theorems.hex_96.hex_d9.Thm_GlobalTheory_KZ_exists_scalar_mod_level
-- name    : GlobalTheory.KZ.exists_scalar_mod_level
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:41:58.876162+00:00
-- url     : https://prove2.me/theorems/96d9a2d5-c9d1-52b8-8def-12e6e0b9fadd
-- title:
--   KZ: exists scalar mod level
-- statement:
--   The KZ construction uses the exists scalar mod level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsScalarGamma1CapGamma0ModLevel.lean#L10-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsScalarGamma1CapGamma0ModLevel.lean#L10-L86

import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_73.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsScalarGamma1CapGamma0ModLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups
open GlobalTheory GlobalTheory.KZ

theorem GlobalTheory.KZ.exists_scalar_mod_level : ∀ (N l a M : ℕ), 0 < N → l.Prime → l ≠ 2 → ¬ l ∣ N → 0 < M → ¬ l ∣ M →
    ∃ c ∈ Gam N l, (∀ g : SL(2, ℤ), c * g * c⁻¹ * g⁻¹ ∈ CongruenceSubgroup.Gamma (M * N * l ^ a)) ∧
      ∀ i j, (((c : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) : ZMod (l ^ a)) = if i = j then -1 else 0 := by sorry
