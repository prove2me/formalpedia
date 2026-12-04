-- Prove2me | Theorems.hex_5d.hex_9d.Thm_GlobalTheory_Reg_compSplit_and_genValInj
-- name    : GlobalTheory.Reg.compSplit_and_genValInj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:22:30.17235+00:00
-- url     : https://prove2.me/theorems/5d9d24c0-4437-55ca-9bb6-2dbb3f2bd523
-- title:
--   Reg: comp Split and gen Val Inj
-- statement:
--   The Reg construction uses the comp Split and gen Val Inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/CompSplitAndGenValInj.lean#L12-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/CompSplitAndGenValInj.lean#L12-L23

import Mathlib
import Definitions.hex_cb.hex_7a.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveOpen
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_5b.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsCuspRestrictComp
import Definitions.hex_46.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EvaluationLawsGenericFramesAtlasHold
import Definitions.hex_51.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_SectionEqZeroOfGenericFramedPointValues
import Definitions.hex_70.hex_77.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CompSplitAndGenValInj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.Reg

theorem GlobalTheory.Reg.compSplit_and_genValInj : ∀ (D : D7) (T : Top D) (h : LawsP T) (j : ℕ) (hj : InR D j), ∀ hG : GenFrEx (T.Q.Xo j) T.Q.c, CompSplitSt h j hG ∧ GenValInjSt h j hG := by sorry
