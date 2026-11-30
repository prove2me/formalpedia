-- Prove2me | Theorems.hex_9f.hex_d3.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_scanl_head_32ca141a7df3
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_scanl_head_32ca141a7df3
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:28:17.942941+00:00
-- url     : https://prove2.me/theorems/9fd3f682-bff7-51fa-b2e3-4474ed9fd055
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows scanl head 32ca141a7df3: P2 M Formalism Main Notions Bridge Lemma  rows scanl head 32ca141a7df3
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows scanl head 32ca141a7df3 construction uses the P2 M Formalism Main Notions Bridge Lemma  rows scanl head 32ca141a7df3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTie.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTie.lean#L12-L13

import Definitions.hex_18.hex_e8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsAll
import Definitions.hex_64.hex_0e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyStatementOfItemsFourSeven
import Definitions.hex_17.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsTie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_scanl_head_32ca141a7df3 (xs : List ℕ) (a : ℕ) : xs.scanl (· + ·) a = a :: (xs.scanl (· + ·) a).tail := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_scanl_head» := P2M_Formalism_MainNotions_BridgeLemma__rows_scanl_head_32ca141a7df3
