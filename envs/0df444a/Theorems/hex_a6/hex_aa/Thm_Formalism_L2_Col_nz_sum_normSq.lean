-- Prove2me | Theorems.hex_a6.hex_aa.Thm_Formalism_L2_Col_nz_sum_normSq
-- name    : Formalism.L2.Col.nz_sum_normSq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T17:53:45.993424+00:00
-- url     : https://prove2.me/theorems/a6aa090a-e781-53fc-92f4-aab617e3ba77
-- title:
--   Col: nz sum norm Sq
-- statement:
--   The Col construction uses the nz sum norm Sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZa.lean#L16-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZa.lean#L16-L25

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

theorem Formalism.L2.Col.nz_sum_normSq (hconj : ∀ (φ : E →+* ℂ) (x : E), φ (star x) = starRingEnd ℂ (φ x)) {ι : Type} [Fintype ι]
    (x : ι → 𝓞 E) (h : ∑ i, star ((x i : 𝓞 E) : E) * ((x i : 𝓞 E) : E) = 1) (φ : E →+* ℂ) :
    ∑ i, Complex.normSq (φ ((x i : 𝓞 E) : E)) = 1 := by sorry
