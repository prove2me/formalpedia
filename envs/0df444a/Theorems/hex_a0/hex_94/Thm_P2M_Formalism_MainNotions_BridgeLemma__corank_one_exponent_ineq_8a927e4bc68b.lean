-- Prove2me | Theorems.hex_a0.hex_94.Thm_P2M_Formalism_MainNotions_BridgeLemma__corank_one_exponent_ineq_8a927e4bc68b
-- name    : P2M_Formalism_MainNotions_BridgeLemma__corank_one_exponent_ineq_8a927e4bc68b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:28:21.855304+00:00
-- url     : https://prove2.me/theorems/a094afb8-5908-5bc3-80dd-a59e3aaef0ba
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  corank one exponent ineq 8a927e4bc68b: P2 M Formalism Main Notions Bridge Lemma  corank one exponent ineq 8a927e4bc68b
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  corank one exponent ineq 8a927e4bc68b construction uses the P2 M Formalism Main Notions Bridge Lemma  corank one exponent ineq 8a927e4bc68b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsOneE.lean#L53-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsOneE.lean#L53-L88

import Definitions.hex_a0.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsOneD
import Definitions.hex_f9.hex_ac.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsNDn
import Definitions.hex_ce.hex_be.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsOneE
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

theorem P2M_Formalism_MainNotions_BridgeLemma__corank_one_exponent_ineq_8a927e4bc68b {m f r c mx C : ℝ} (hm : m = 2 * r + 2) (hr : 0 ≤ r) (hf : 1 ≤ f) (hc : 0 ≤ c) (hmx : 0 ≤ mx)
    (hC : 4 + 2 * (c ^ 2 + 2 * mx) * (c + 1) ≤ C ^ 2) :
    1 + 12 * f * (r + 1) ^ 2 + (c ^ 2 * m ^ 3 * f + 4 * (mx * m ^ 2 * f * (r + 1))) *
        (2 * (2 * (c * r ^ 2)) + 2 * (c * r ^ 2) + 6 * (r + 1) ^ 2) ≤ C * m ^ 2 * f * (C * m ^ 3) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«corank_one_exponent_ineq» := P2M_Formalism_MainNotions_BridgeLemma__corank_one_exponent_ineq_8a927e4bc68b
