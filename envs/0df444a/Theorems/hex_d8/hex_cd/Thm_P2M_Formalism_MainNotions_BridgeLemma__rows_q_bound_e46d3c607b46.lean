-- Prove2me | Theorems.hex_d8.hex_cd.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_q_bound_e46d3c607b46
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_q_bound_e46d3c607b46
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:10:14.831118+00:00
-- url     : https://prove2.me/theorems/d8cd3497-d536-5050-b2fa-9d046deb6728
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows q bound e46d3c607b46: P2 M Formalism Main Notions Bridge Lemma  rows q bound e46d3c607b46
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows q bound e46d3c607b46 construction uses the P2 M Formalism Main Notions Bridge Lemma  rows q bound e46d3c607b46 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsNDF.lean#L11-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsNDF.lean#L11-L39

import Definitions.hex_f9.hex_ac.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsNDn
import Definitions.hex_d8.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsNDF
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

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_q_bound_e46d3c607b46 {m k r c cf a2 : ℝ} (hm : m = 2 * r + 2) (hr : 0 ≤ r) (hk : m + 3 ≤ k) (hc : 0 ≤ c) (hcf : cf ≤ m)
    (ha2 : a2 ≤ k) :
    (r + 1) * (4 * (c * k) + 4 * (c * (k + m) * m + c * cf) + 4 * (c * r ^ 2) + a2 / 2 + 12 * (r + 1) ^ 2) + 1 ≤
      (9 * c + 3) * k * m ^ 2 := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_q_bound» := P2M_Formalism_MainNotions_BridgeLemma__rows_q_bound_e46d3c607b46
