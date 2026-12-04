-- Prove2me | Theorems.hex_a1.hex_19.Thm_Formalism_L2_Col_nz_mono
-- name    : Formalism.L2.Col.nz_mono
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T17:52:50.611156+00:00
-- url     : https://prove2.me/theorems/a119c5d3-0d26-52a9-99c7-a71ecec117c0
-- title:
--   Col: nz mono
-- statement:
--   The Col construction uses the nz mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZa.lean#L50-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZa.lean#L50-L69

import Mathlib
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_6a.hex_58.Def_Formalism_LocalToGlobal_Columns_RowFormsNZa
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem Formalism.L2.Col.nz_mono (hconj : ∀ (φ : E →+* ℂ) (x : E), φ (star x) = starRingEnd ℂ (φ x)) {ι : Type} [Fintype ι]
    (x : ι → 𝓞 E) (h : ∑ i, star ((x i : 𝓞 E) : E) * ((x i : 𝓞 E) : E) = 1) :
    ∃ i, star ((x i : 𝓞 E) : E) * ((x i : 𝓞 E) : E) = 1 ∧ ∀ j, j ≠ i → x j = 0 := by sorry
