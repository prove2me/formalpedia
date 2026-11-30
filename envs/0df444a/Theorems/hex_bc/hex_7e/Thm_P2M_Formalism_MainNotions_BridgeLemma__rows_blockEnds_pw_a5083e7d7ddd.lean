-- Prove2me | Theorems.hex_bc.hex_7e.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_blockEnds_pw_a5083e7d7ddd
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_blockEnds_pw_a5083e7d7ddd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:27:52.177081+00:00
-- url     : https://prove2.me/theorems/bc7e5b2c-dfbb-5395-ac11-0545503b991a
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows block Ends pw a5083e7d7ddd: P2 M Formalism Main Notions Bridge Lemma  rows block Ends pw a5083e7d7ddd
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows block Ends pw a5083e7d7ddd construction uses the P2 M Formalism Main Notions Bridge Lemma  rows block Ends pw a5083e7d7ddd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTie.lean#L39-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTie.lean#L39-L45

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

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_blockEnds_pw_a5083e7d7ddd {i : ℕ} (p : Point ℂ i) :
    (ptBlockEnds p).Pairwise (· < ·) ∧ ∀ y ∈ ptBlockEnds p, 0 < y := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_blockEnds_pw» := P2M_Formalism_MainNotions_BridgeLemma__rows_blockEnds_pw_a5083e7d7ddd
