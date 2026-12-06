-- Prove2me | Theorems.hex_68.hex_0e.Thm_GlobalTheory_LevGeo_RankBd_pnorm_fac_pos
-- name    : GlobalTheory.LevGeo.RankBd.pnorm_fac_pos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:09:56.345728+00:00
-- url     : https://prove2.me/theorems/680e64de-6d67-5b85-9c4a-341ea3c855ad
-- title:
--   Rank Bd: pnorm fac pos
-- statement:
--   The Rank Bd construction uses the pnorm fac pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspFormsFiniteDimensional.lean#L31-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspFormsFiniteDimensional.lean#L31-L38

import Mathlib
import Definitions.hex_46.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifOfSpaceEq
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_b3.hex_05.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MeanLogSupNormLowerBoundCmFrameNonvanishingStatement
import Definitions.hex_25.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_BaseNorm
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_10.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FiniteAndFinrankLeOfPointwise
import Definitions.hex_04.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedFrameSumPositiveStatement
import Definitions.hex_78.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumWeightSpreadLeExponentNormAddStatement
import Definitions.hex_e8.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ReadingLinearIndependentAndInjective
import Definitions.hex_5a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LawsFieldsSeparately
import Definitions.hex_93.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CuspSquareIntegrableIffUnfolded
import Definitions.hex_fd.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormsFiniteDimensional
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.Theta Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.AllWt GlobalTheory.LevGeo
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.LevGeo GlobalTheory.LevGeo.RankBd
variable {D : D7} {r : ℕ} {Comp : Type} [Fintype Comp] {X : Comp → Data D.host.E r}

theorem GlobalTheory.LevGeo.RankBd.pnorm_fac_pos (Y : Data D.host.E r) (la : Wt Y.Ψ r) {x : Frame Y.Ψ r} (hx : x ∈ Y.dom) :
    0 < ∏ τ, ∏ i : Fin r, ‖dmin Y.Gm x τ i.succ / dmin Y.Gm x τ i.castSucc‖ ^ (-(la τ i : ℝ) / 2) := by sorry
