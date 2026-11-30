-- Prove2me | Theorems.hex_c4.hex_e7.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_max_cmp_b35d4f344f6f
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_max_cmp_b35d4f344f6f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:01:19.550512+00:00
-- url     : https://prove2.me/theorems/c4e7735f-acf2-54d2-8e3d-1a1a6f84cbee
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows max cmp b35d4f344f6f: P2 M Formalism Main Notions Bridge Lemma  rows max cmp b35d4f344f6f
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows max cmp b35d4f344f6f construction uses the P2 M Formalism Main Notions Bridge Lemma  rows max cmp b35d4f344f6f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L229-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L229-L253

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
variable {D : D7}

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_max_cmp_b35d4f344f6f {b x c Ch M : ℝ} (hb : 1 ≤ b) (hx : 0 ≤ x) (hM : 0 ≤ M) :
    max 1 (x / b ^ (c * M)) ≤ b ^ (max (Ch - c) 0 * M) * max 1 (x / b ^ (Ch * M)) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_max_cmp» := P2M_Formalism_MainNotions_BridgeLemma__rows_max_cmp_b35d4f344f6f
