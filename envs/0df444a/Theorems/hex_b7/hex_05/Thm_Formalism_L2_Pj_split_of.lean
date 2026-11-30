-- Prove2me | Theorems.hex_b7.hex_05.Thm_Formalism_L2_Pj_split_of
-- name    : Formalism.L2.Pj.split_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:15:51.143805+00:00
-- url     : https://prove2.me/theorems/b705578f-d3c4-549f-84b3-aa59d86c83e8
-- title:
--   Pj: split of
-- statement:
--   The Pj construction uses the split of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/CurveLocInst.lean#L39-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/CurveLocInst.lean#L39-L45

import Definitions.hex_47.hex_0e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveAsm
import Definitions.hex_6a.hex_23.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLoc
import Definitions.hex_8b.hex_76.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveCountB
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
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
variable {D : D7} {T : Top D} (h : LawsP T) (j : ℕ) (hj : InR D j) (hG : GenFrEx (T.Q.Xo j) T.Q.c)
  (hT : GenFromTest (T.Q.Xo j) T.Q.c hG)

theorem Formalism.L2.Pj.split_of (hC : CompSplitSt h j hG) {ka wL wF : WeightFamilies.Wt D j} (G : GlobalFamilyData (recPlus h j hj) ka wL wF)
    (Z : Comp (T.Q.Xo j) T.Q.c) (k : Fin G.N) :
    ∃ g : (recB h.toLawsCore).Cusp j wL,
      formsEvR j hG hT Z ((recPlus h j hj).inc wL g) = formsEvR j hG hT Z ((recPlus h j hj).inc wL (G.w k)) ∧
      ∀ Z', Z' ≠ Z → formsEvR j hG hT Z' ((recPlus h j hj).inc wL g) = 0 := by sorry
