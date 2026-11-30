-- Prove2me | Theorems.hex_52.hex_d2.Thm_Formalism_MainNotions_BridgeLemma_geo_castLE_eq
-- name    : Formalism.MainNotions.BridgeLemma.geo_castLE_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T07:52:56.077466+00:00
-- url     : https://prove2.me/theorems/52d22bd4-9bad-4477-8c70-47183a0f70e9
-- title:
--   Bridge Lemma: geo cast LE eq
-- statement:
--   The Bridge Lemma construction uses the geo cast LE eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CellGeo.lean#L176-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CellGeo.lean#L176-L177

import Definitions.hex_bf.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellDef
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_55.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellGeo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.S Formalism.BasicNotions Matrix
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
variable {j : ℕ} (hj : j ≤ r + 1)

theorem Formalism.MainNotions.BridgeLemma.geo_castLE_eq (b : Fin j) (hb : b.val < r) : Fin.castLE hj b = Fin.castSucc ⟨b.val, hb⟩ := by sorry
