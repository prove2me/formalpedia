-- Prove2me | Theorems.hex_7b.hex_cd.Thm_GlobalTheory_FinalJoin_RecordRun_exists_pageRun_record_sub_four
-- name    : GlobalTheory.FinalJoin.RecordRun.exists_pageRun_record_sub_four
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:04:33.39722+00:00
-- url     : https://prove2.me/theorems/7bcd6bdf-b82b-5474-8c92-09a6c799d56c
-- title:
--   Record Run: exists page Run record sub four
-- statement:
--   The Record Run construction uses the exists page Run record sub four property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsPageRunRecordSubFour.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsPageRunRecordSubFour.lean#L13-L15

import Mathlib
import Definitions.hex_56.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_ConclOfInputs4
import Definitions.hex_37.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NoCommonZeroSt
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_0b.hex_77.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPageRunRecord
import Definitions.hex_41.hex_48.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPageRunRecordSubFour
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.FinalJoin GlobalTheory.FinalJoin.RecordRun
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.RunJoin GlobalTheory.RunIn GlobalTheory.FinalJoin

theorem GlobalTheory.FinalJoin.RecordRun.exists_pageRun_record_sub_four : ∃ CK : ℝ, ∀ (D : D7) (L : SizeData₂ D) (Pm : ParameterChoice' D L) (Tp : ParamsT D L Pm) (hK : DV.KapDef D), SizesAt L → Pm.CnW = 10 → (∀ i, Real.log (D.host.g i) ≤ 9 * L.sc.L + 1) → (10 : ℝ) ^ 60 ≤ L.sc.x → 1000 ≤ Tp.CP → Tp.CP ^ 20 ≤ zBase L → ∀ (B : WeightFamilies.Prov D) (Q : ModuliIntegralCharts.Prov D) (j : ℕ) (X : PJ D B Q j), InR D j → OPO L B → PageRun L X ⟨CK, 20, Tp.CP, Tp.eP, Tp.CP, Tp.eP, 7⟩ Tp.CP Tp.eP L.Ct (kaR Tp hK j) (lR Tp hK j) (fR Tp hK j) Tp.TO Tp.nP Tp.nWn (LevelStarExponents.h0 L - 4) := by sorry
