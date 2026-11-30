-- Prove2me | Theorems.hex_9a.hex_83.Thm_Formalism_L2_Pj_esec_inc_apply
-- name    : Formalism.L2.Pj.esec_inc_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:44:46.170927+00:00
-- url     : https://prove2.me/theorems/9a83f6e4-a0a9-53cd-8bd0-4f79d404e2aa
-- title:
--   Pj: esec inc apply
-- statement:
--   The Pj construction uses the esec inc apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ESecPfA.lean#L29-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ESecPfA.lean#L29-L30

import Definitions.hex_cb.hex_7a.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveOpen
import Definitions.hex_47.hex_ab.Def_Formalism_LocalToGlobal_ProjectiveLattices_ESecPfA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {D : D7} {T : Top D} (h : LawsP T) {j : ℕ} (hj : InR D j)
include h hj

theorem Formalism.L2.Pj.esec_inc_apply {w : WeightFamilies.Wt D j} (F : (recB h.toLawsCore).Cusp j w) :
    (recPJ h j hj).inc w F = AddMonoidAlgebra.single (deg w) (F : T.R j) := by sorry
