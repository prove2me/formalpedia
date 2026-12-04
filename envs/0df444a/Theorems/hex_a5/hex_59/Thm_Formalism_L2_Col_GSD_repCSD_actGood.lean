-- Prove2me | Theorems.hex_a5.hex_59.Thm_Formalism_L2_Col_GSD_repCSD_actGood
-- name    : Formalism.L2.Col.GSD.repCSD_actGood
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:04:00.485254+00:00
-- url     : https://prove2.me/theorems/a5592e56-19a5-5c7b-bac0-4be8e6c7e150
-- title:
--   GSD: rep CSD act Good
-- statement:
--   The GSD construction uses the rep CSD act Good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsLemmas.lean#L299-L327
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsLemmas.lean#L299-L327

import Mathlib
import Definitions.hex_ba.hex_73.Def_Formalism_LocalToGlobal_Columns_RowForms
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues

theorem Formalism.L2.Col.GSD.repCSD_actGood {K : Type} [Field K] [NumberField K] [StarRing K] (S : GSD K) (h : S.Ok) {A : Type} [Group A]
    [Fintype A] (r : Representation K A S.EqFun)
    (h1 : ∀ a φ ψ, S.ip h (r a φ) (r a ψ) = S.ip h φ ψ)
    (h2 : ∀ a φ, φ ∈ S.intNab → r a φ ∈ S.intNab) (h3 : ∀ a φ, φ ∈ S.intDel → r a φ ∈ S.intDel) :
    (S.toCSD h).ActGood (S.repCSD h r) := by sorry
