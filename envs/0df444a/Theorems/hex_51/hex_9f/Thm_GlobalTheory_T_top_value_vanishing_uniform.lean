-- Prove2me | Theorems.hex_51.hex_9f.Thm_GlobalTheory_T_top_value_vanishing_uniform
-- name    : GlobalTheory.T.top_value_vanishing_uniform
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:23:22.174326+00:00
-- url     : https://prove2.me/theorems/519fc4c8-a9d5-5345-887c-9cdff3b9f928
-- title:
--   T: top value vanishing uniform
-- statement:
--   The T construction uses the top value vanishing uniform property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TopValueVanishingUniformStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TopValueVanishingUniformStatement.lean#L9-L10

import Mathlib
import Definitions.hex_6c.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TopValueVanishingUniform
import Definitions.hex_7b.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PeriodSingle
import Definitions.hex_d7.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MovedReadingSameMapsBaseReadingAgrees
import Definitions.hex_28.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TopValueVanishingUniformStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_03.hex_68.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_fam
import Theorems.hex_4d.hex_d5.Thm_GlobalTheory_ArcPull_IsFibreIso_fam
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Fc GlobalTheory.MiS GlobalTheory.Fam
open Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.top_value_vanishing_uniform : ∀ {hL : GlobalTheory.Published.LocalLanglandsGL} {p : Bl.Prm hL} {K : Ctx} (q : Bl.WPt p.s K) {c : ℝ} (b : Bundle (q.w.D q.Z) q.O c), Bl.BWit q b → ∀ (t : (packB b).P.T) (φ : GlobalTheory.TopVal.Frm q.w.I ((packB b).P.I.tup t)) (x : (packB b).P.A3.A.fam.amb.FR t), GlobalTheory.TopVal.IsRes φ x → (∀ g y, GlobalTheory.Core.Rk.Top.HasMat g y → GlobalTheory.TopVal.IsUni q.B y → GlobalTheory.TopVal.pkAt (I := q.w.I) (l := q.w.l) (Z := q.Z) (packB b) t x g = 0) → ∀ d, GlobalTheory.TopVal.val φ d = 0 := by sorry
