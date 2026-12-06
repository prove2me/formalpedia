-- Prove2me | Theorems.hex_73.hex_fb.Thm_GlobalTheory_RunIn_exists_net_max_at_goodEmb
-- name    : GlobalTheory.RunIn.exists_net_max_at_goodEmb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:44:32.641712+00:00
-- url     : https://prove2.me/theorems/73fb66fc-f8ae-57bc-9877-2d6354326e35
-- title:
--   Run In: exists net max at good Emb
-- statement:
--   The Run In construction uses the exists net max at good Emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsNetMaxAtGoodEmb.lean#L16-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsNetMaxAtGoodEmb.lean#L16-L41

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_37.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NoCommonZeroSt
import Definitions.hex_bf.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupGenTies
import Definitions.hex_e4.hex_1f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LatOfLamSt
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_17.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsNetAllComponentsMax
import Definitions.hex_80.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsRankOneCuspDataLogBoundsStatement
import Definitions.hex_fb.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsClearingIntegersPrincipalDatumHostStatement
import Definitions.hex_90.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LogCardComponentsLeAtGoodEmbeddingStatement
import Definitions.hex_77.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsNetMaxAtGoodEmb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections GlobalTheory.RunIn
open GlobalTheory GlobalTheory.RunIn

theorem GlobalTheory.RunIn.exists_net_max_at_goodEmb : ∀ (D : D7) (T : Top D) (_h : LawsP T), GamAt T.toCore → ∀ (large₂ : SizeData₂ D) (j : ℕ) (_hj : InR D j) (w : WeightFamilies.Wt D j), ReciprocityTheory.ChartRestriction.G.PullbackSections.SupBoundPageRows D large₂ w → 2 ≤ large₂.sc.L → D.R.r ≤ w.n → 16 ≤ D.R.f → ∀ σ : T.Q.c.F →+* ℂ, GoodEmb T.Q.c σ → ∃ NN : Finset (FPt (T.U j σ).X), NN.Nonempty ∧ (∀ P ∈ holSub (T.U j σ).X (laU (T.U j σ) (wtA w) w.n), ∃ p ∈ NN, supN (T.U j σ).X (laU (T.U j σ) (wtA w) w.n) P ≤ 4 * ((T.U j σ).X p.1).pnorm (laU (T.U j σ) (wtA w) w.n p.1) (P p.1) p.2) ∧ Real.log (16 * NN.card) ≤ 1041 * Zb D large₂ ^ 3 := by sorry
