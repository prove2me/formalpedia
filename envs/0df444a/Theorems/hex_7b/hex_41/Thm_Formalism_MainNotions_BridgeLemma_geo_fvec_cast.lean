-- Prove2me | Theorems.hex_7b.hex_41.Thm_Formalism_MainNotions_BridgeLemma_geo_fvec_cast
-- name    : Formalism.MainNotions.BridgeLemma.geo_fvec_cast
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T07:39:23.306735+00:00
-- url     : https://prove2.me/theorems/7b416fae-0304-4403-8a81-2ef80205d0ff
-- title:
--   Bridge Lemma: geo fvec cast
-- statement:
--   The Bridge Lemma construction uses the geo fvec cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CellGeo.lean#L104-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CellGeo.lean#L104-L105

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

theorem Formalism.MainNotions.BridgeLemma.geo_fvec_cast (F : FlagG S r T) (a : Fin r) : F.fvec a.castSucc = F.e a := by sorry
