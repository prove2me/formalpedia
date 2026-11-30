-- Prove2me | Theorems.hex_ba.hex_f9.Thm_P2M_Formalism_MainNotions_BridgeLemma__rowsT_chSh_nonneg_745b87e1014a
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rowsT_chSh_nonneg_745b87e1014a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:00:54.923125+00:00
-- url     : https://prove2.me/theorems/baf9a9cb-00e5-526e-b6a6-f9429f208d7b
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows T ch Sh nonneg 745b87e1014a: P2 M Formalism Main Notions Bridge Lemma  rows T ch Sh nonneg 745b87e1014a
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows T ch Sh nonneg 745b87e1014a construction uses the P2 M Formalism Main Notions Bridge Lemma  rows T ch Sh nonneg 745b87e1014a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L829-L832
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L829-L832

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_29.hex_ec.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsTrm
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
open NumberField
variable {D : D7}

theorem P2M_Formalism_MainNotions_BridgeLemma__rowsT_chSh_nonneg_745b87e1014a (T T' : ℕ) (F : LFlag (hS D) D.R.rS (T : D.host.E)) (F' : LFlag (hS D) D.R.rS (T' : D.host.E))
    (φ : D.host.E →+* ℂ) : 0 ≤ chSh T T' F F' φ := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rowsT_chSh_nonneg» := P2M_Formalism_MainNotions_BridgeLemma__rowsT_chSh_nonneg_745b87e1014a
