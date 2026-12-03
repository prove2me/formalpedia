-- Prove2me | Theorems.hex_66.hex_96.Thm_Formalism_L2_G_Cmp_yv_span
-- name    : Formalism.L2.G.Cmp.yv_span
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T05:11:35.627256+00:00
-- url     : https://prove2.me/theorems/66964b06-521a-5892-b3f1-30c1dec7cd03
-- title:
--   Cmp: yv span
-- statement:
--   The Cmp construction uses the yv span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/YvRatOfValRat.lean#L261-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/YvRatOfValRat.lean#L261-L267

import Definitions.hex_69.hex_e5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_OperatorsPreserveLattices
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_0f.hex_ae.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_YvRatOfValRat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.MainNotions.G Formalism.BasicNotions
variable {D : D7} (c : LatCmp D)

theorem Formalism.L2.G.Cmp.yv_span {p : ℕ} (G : GAtP p) (v : Fin G.P.nV) (F : G.Fn)
    (hF : F ∈ Submodule.span G.Kf (G.M : Set G.Fn)) (D' : D7) : G.yv v F ∈ Submodule.span G.Kf (G.M : Set G.Fn) := by sorry
