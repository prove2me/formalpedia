-- Prove2me | Theorems.hex_b2.hex_bb.Thm_KernelRank_finiteDimensional_translateSpan_ofReal
-- name    : KernelRank.finiteDimensional_translateSpan_ofReal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-23T02:05:45.197397+00:00
-- url     : https://prove2.me/theorems/b2bbb5ba-86f1-4a1b-aa87-69e4a1875b19
-- title:
--   Kernel Rank: finite Dimensional translate Span of Real
-- statement:
--   The Kernel Rank construction uses the finite Dimensional translate Span of Real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/OlliNiemitalo/kernel-rank-lean/blob/a406bf6714fea09066eb0ef896d01df205145675/KernelRankLean/TranslationSemigroup.lean#L51-L61
-- source:
--   https://github.com/OlliNiemitalo/kernel-rank-lean/blob/a406bf6714fea09066eb0ef896d01df205145675/KernelRankLean/TranslationSemigroup.lean#L51-L61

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

theorem KernelRank.finiteDimensional_translateSpan_ofReal (φ : ℝ → ℝ)
    [FiniteDimensional ℝ (translateSpan φ)] :
    FiniteDimensional ℂ (translateSpan (fun t => (φ t : ℂ))) := by sorry
