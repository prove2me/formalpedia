-- Prove2me | Theorems.hex_9d.hex_31.Thm_KernelRank_shiftCLM_add
-- name    : KernelRank.shiftCLM_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-23T02:05:50.347739+00:00
-- url     : https://prove2.me/theorems/9d31cbf8-26a1-4ee3-afc7-45fa513e3b34
-- title:
--   Kernel Rank: shift CLM add
-- statement:
--   The Kernel Rank construction uses the shift CLM add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/OlliNiemitalo/kernel-rank-lean/blob/a406bf6714fea09066eb0ef896d01df205145675/KernelRankLean/TranslationSemigroup.lean#L132-L135
-- source:
--   https://github.com/OlliNiemitalo/kernel-rank-lean/blob/a406bf6714fea09066eb0ef896d01df205145675/KernelRankLean/TranslationSemigroup.lean#L132-L135

import Definitions.hex_55.hex_85.Def_ImportCompatibility_Normability
import Definitions.hex_86.hex_c6.Def_KernelRankLean_Translations
import Definitions.hex_6d.hex_68.Def_KernelRankLean_Semigroup
import Definitions.hex_a7.hex_dc.Def_KernelRankLean_Complexification
import Definitions.hex_a9.hex_bb.Def_KernelRankLean_TranslationSemigroup
set_option autoImplicit true
open NNReal
open KernelRank
variable {𝕜 : Type*} [Field 𝕜]
variable (φ : ℝ → 𝕜)
variable (ψ : ℝ → ℂ) [FiniteDimensional ℂ (translateSpan ψ)]
attribute [local instance] translateNormedAddCommGroup translateNormedSpace translateUniformSpace
attribute [local instance] translateCompleteSpace

theorem KernelRank.shiftCLM_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    shiftCLM ψ (s + t) = shiftCLM ψ s * shiftCLM ψ t := by sorry
