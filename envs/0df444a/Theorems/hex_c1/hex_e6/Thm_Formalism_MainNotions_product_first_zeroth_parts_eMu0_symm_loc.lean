-- Prove2me | Theorems.hex_c1.hex_e6.Thm_Formalism_MainNotions_product_first_zeroth_parts_eMu0_symm_loc
-- name    : Formalism.MainNotions.product_first_zeroth_parts.eMu0_symm_loc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:07:19.39658+00:00
-- url     : https://prove2.me/theorems/c1e65b81-15a7-5680-88a1-fb627747c9b9
-- title:
--   product first zeroth parts: e Mu0 symm loc
-- statement:
--   The product first zeroth parts construction uses the e Mu0 symm loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/WachTwistLocalTheory.lean#L406-L417
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/WachTwistLocalTheory.lean#L406-L417

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_54.hex_4f.Def_Formalism_SharpRestriction_GlobalSchurBounds_WachTwistLocalTheory
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts
open Formalism.BasicNotions Classical NumberField
open Formalism.BasicNotions.DV
variable {D : D7}

theorem Formalism.MainNotions.product_first_zeroth_parts.eMu0_symm_loc (T : TwForms D) (u : D.what₂.Word) (j : ℕ) (hj : j ≤ D.R.m) (w : D.what₂.places.Pl) :
    ∀ y ∈ (T.fm u D.what₂.mu0).S j w, (T.eMu0 u j hj).symm y ∈ (D.fm u).S j w := by sorry
