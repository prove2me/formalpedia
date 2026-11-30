-- Prove2me | Theorems.hex_a6.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_geo_Y_apply
-- name    : Formalism.MainNotions.BridgeLemma.geo_Y_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T08:07:57.748559+00:00
-- url     : https://prove2.me/theorems/a6d07663-1d25-47d0-8f04-663d29bc174e
-- title:
--   Bridge Lemma: geo Y apply
-- statement:
--   The Bridge Lemma construction uses the geo Y apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CellGeo.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CellGeo.lean#L27-L30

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

theorem Formalism.MainNotions.BridgeLemma.geo_Y_apply (v w : ι → S.V) (y : S.V) : geoY v w y = ∑ i, geoC v i y • w i := by sorry
