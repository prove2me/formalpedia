-- Prove2me | Theorems.hex_59.hex_78.Thm_Formalism_MainNotions_BridgeLemma_geo_C_apply
-- name    : Formalism.MainNotions.BridgeLemma.geo_C_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:10:41.571492+00:00
-- url     : https://prove2.me/theorems/5978e39d-3504-5150-923d-8a6fef1e6590
-- title:
--   Bridge Lemma: geo C apply
-- statement:
--   The Bridge Lemma construction uses the geo C apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CellGeo.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CellGeo.lean#L21-L25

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

theorem Formalism.MainNotions.BridgeLemma.geo_C_apply (v : ι → S.V) (i : ι) (y : S.V) :
    geoC v i y = ∑ k, (geoGram v)⁻¹ i k * S.hT (v k) y := by sorry
