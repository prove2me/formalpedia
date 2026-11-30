-- Prove2me | Theorems.hex_8d.hex_7d.Thm_Formalism_MainNotions_BridgeLemma_geo_Y_v
-- name    : Formalism.MainNotions.BridgeLemma.geo_Y_v
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:04:06.483577+00:00
-- url     : https://prove2.me/theorems/8d7d8aba-8f22-4722-aacf-9c50ef3c46fe
-- title:
--   Bridge Lemma: geo Y v
-- statement:
--   The Bridge Lemma construction uses the geo Y v property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CellGeo.lean#L53-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CellGeo.lean#L53-L56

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem Formalism.MainNotions.BridgeLemma.geo_Y_v (v w : ι → S.V) (h : IsUnit (geoGram v).det) (l : ι) : geoY v w (v l) = w l := by sorry
