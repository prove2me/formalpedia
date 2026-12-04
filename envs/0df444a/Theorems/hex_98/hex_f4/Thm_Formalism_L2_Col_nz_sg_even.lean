-- Prove2me | Theorems.hex_98.hex_f4.Thm_Formalism_L2_Col_nz_sg_even
-- name    : Formalism.L2.Col.nz_sg_even
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T17:53:45.632165+00:00
-- url     : https://prove2.me/theorems/98f40730-fff0-5f98-b494-4bb4cab27364
-- title:
--   Col: nz sg even
-- statement:
--   The Col construction uses the nz sg even property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZw.lean#L171-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZw.lean#L171-L193

import Mathlib
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_ba.hex_73.Def_Formalism_LocalToGlobal_Columns_RowForms
import Definitions.hex_a8.hex_46.Def_Formalism_LocalToGlobal_Columns_RowFormsNZw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions
variable {X : Fields} {Word : Type} {R : Ranks} {W : Wts X Word R}

theorem Formalism.L2.Col.nz_sg_even (hW : W.Ok) (hf : Even X.f) (he : ∀ j : Fin R.m, ∃ z : ℤ, ∑ τ, (W.row τ).e j = 2 * (z : ℚ))
    (a : Fin (R.N R.m - 1)) (ha : R.r ≤ a.1) : Even (∑ τ, (W.sgTrue τ).w (posX R a)) := by sorry
