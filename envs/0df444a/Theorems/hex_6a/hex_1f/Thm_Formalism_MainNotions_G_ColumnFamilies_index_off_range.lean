-- Prove2me | Theorems.hex_6a.hex_1f.Thm_Formalism_MainNotions_G_ColumnFamilies_index_off_range
-- name    : Formalism.MainNotions.G.ColumnFamilies.index_off_range
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:35:13.458882+00:00
-- url     : https://prove2.me/theorems/6a1ff5fd-1ddf-4cfc-a10f-fdad442aab02
-- title:
--   Column Families: index off range
-- statement:
--   The Column Families construction uses the index off range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/IndexOffRange.lean#L121-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/IndexOffRange.lean#L121-L145

import Definitions.hex_16.hex_71.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_RestPathFrom
import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_01.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_IndexOffRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.ColumnFamilies.index_off_range {N n : ℕ} (mu : Fin (N + 1) → Fin n → ℤ) (I : ℤ → Finset (Fin n))
    (h : ∀ c, (I c).card = if 1 ≤ c then colH (pEnd mu) c else n - colH (pEnd mu) c) (c : ℤ)
    (hc : c ∉ colRange mu) : I c = ∅ := by sorry
