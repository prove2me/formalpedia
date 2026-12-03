-- Prove2me | Theorems.hex_bb.hex_4a.Thm_Formalism_L2_Col_coefMap_comp_inv
-- name    : Formalism.L2.Col.coefMap_comp_inv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T08:13:45.305358+00:00
-- url     : https://prove2.me/theorems/bb4a441a-b973-539f-8e13-f8c7f8817111
-- title:
--   Col: coef Map comp inv
-- statement:
--   The Col construction uses the coef Map comp inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/HFSData.lean#L129-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/HFSData.lean#L129-L134

import Mathlib
import Definitions.hex_ba.hex_73.Def_Formalism_LocalToGlobal_Columns_RowForms
import Definitions.hex_40.hex_51.Def_Formalism_LocalToGlobal_Divisibility_TuplesLemmas
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_1a.hex_59.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSData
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
open Formalism.BasicNotions Formalism.L2.DIV
variable {K L : Type} [Field K] [Field L] (ι : K →+* L)

theorem Formalism.L2.Col.coefMap_comp_inv {G : Type} [Group G] (f : G →* Kˣ) :
    ((Units.map ι.toMonoidHom).comp f)⁻¹ = (Units.map ι.toMonoidHom).comp f⁻¹ := by sorry
