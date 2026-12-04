-- Prove2me | Theorems.hex_9d.hex_8e.Thm_Formalism_L2_Col_normOne_conj
-- name    : Formalism.L2.Col.normOne_conj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T17:53:26.386243+00:00
-- url     : https://prove2.me/theorems/9d8ea45f-2acb-509a-bd34-55b63cef2787
-- title:
--   Col: norm One conj
-- statement:
--   The Col construction uses the norm One conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/InvariantSubspaceNonzeroXOfRegular.lean#L236-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/InvariantSubspaceNonzeroXOfRegular.lean#L236-L238

import Mathlib
import Definitions.hex_ba.hex_1d.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceCoordsX
import Definitions.hex_bb.hex_e4.Def_Formalism_LocalToGlobal_Columns_RowFormsNZ
import Definitions.hex_26.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PDetAll
import Definitions.hex_45.hex_cc.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceNonzeroXOfRegular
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
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem Formalism.L2.Col.normOne_conj {x x' : 𝓞 E} (hx : star ((x : 𝓞 E) : E) * ((x : 𝓞 E) : E) = 1)
    (hx' : ((x' : 𝓞 E) : E) = star ((x : 𝓞 E) : E)) : star ((x' : 𝓞 E) : E) * ((x' : 𝓞 E) : E) = 1 := by sorry
