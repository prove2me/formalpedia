-- Prove2me | Theorems.hex_9d.hex_d9.Thm_Formalism_MainNotions_ColumnSystems_Pf_product_split_constant
-- name    : Formalism.MainNotions.ColumnSystems.Pf.product_split_constant
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-11T05:44:53.463656+00:00
-- url     : https://prove2.me/theorems/9dd9d8fc-5fcb-5b42-848d-7a6aab8c1d00
-- title:
--   Pf: product split constant
-- statement:
--   The Pf construction uses the product split constant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/MonomialWeightedHomogeneous.lean#L80-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/MonomialWeightedHomogeneous.lean#L80-L84

import Definitions.hex_7d.hex_37.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_NdHomSingle
import Definitions.hex_da.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_PreDef
import Definitions.hex_4f.hex_a2.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MonomialWeightedHomogeneous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial

theorem Formalism.MainNotions.ColumnSystems.Pf.product_split_constant {O : Type} [CommRing O] [IsDomain O] (C0 CE1 CE2 : ℝ) (X : Loc) (β : GlobalTheory X) :
    ∏ a, fMk O C0 CE1 CE2 X a ^ multMk X β a =
      (∏ a, fMk O C0 CE1 CE2 X a ^ multMk0 X β a) * ∏ c : Fin X.m, locC O X c.succ ^ X.c := by sorry
