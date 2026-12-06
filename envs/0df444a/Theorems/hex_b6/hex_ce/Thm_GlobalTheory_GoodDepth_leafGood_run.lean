-- Prove2me | Theorems.hex_b6.hex_ce.Thm_GlobalTheory_GoodDepth_leafGood_run
-- name    : GlobalTheory.GoodDepth.leafGood_run
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:51:40.925282+00:00
-- url     : https://prove2.me/theorems/b6ce0b92-07b1-5306-902d-e6ebc7c7e9a3
-- title:
--   Good Depth: leaf Good run
-- statement:
--   The Good Depth construction uses the leaf Good run property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/DepthLeafGoodPrimesOfPointData.lean#L47-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/DepthLeafGoodPrimesOfPointData.lean#L47-L89

import Mathlib
import Definitions.hex_36.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Jets_DepthNumbersThresholdEq
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmQuadraticFormEqAlternatingForm
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_7e.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsIntegralChartIntegralFramedPointStatement
import Definitions.hex_34.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FirstRowsBoundAndSizesBoundsStatement
import Definitions.hex_86.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DepthTableGoodPrimeLeafStatement
import Definitions.hex_4f.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GoodPrimeWeightHypothesesOfDepthParametersStatement
import Definitions.hex_13.hex_38.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RealPlacesMatchCmTypeFrobeniusOfParametersStatement
import Definitions.hex_e8.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightExponentsEmbeddingsDegreeStatement
import Definitions.hex_29.hex_10.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DepthLeafGoodPrimesOfPointData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.DIV Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.FormalSeriesBounds GlobalTheory.GoodDepth GlobalTheory.RunDepth
open GlobalTheory GlobalTheory.GoodDepth
set_option maxHeartbeats 1000000

theorem GlobalTheory.GoodDepth.leafGood_run : ∃ C0 : ℝ, ∀ (D : D7) (L : SizeData₂ D) (Pm : ParameterChoice' D L) (Tp : ParamsT D L Pm) (hK : DV.KapDef D) (T : Core D), LawsM T → ∀ (EX : ErrX D) [StarRing (𝓞 D.host.E)] (K : Type) [Field K] [NumberField K] [StarRing K] [Algebra (𝓞 T.Q.c.F) (𝓞 K)] [Algebra.IsIntegral (𝓞 T.Q.c.F) (𝓞 K)] [Algebra (𝓞 D.host.E) K] (Bs : DefBase K) (Df : DefSide Bs) (S : IndefData Df) (P : Type) [Group P] [Finite P] (oc : OnConst) (O : OnObj S P oc) (ι : Bs.J → ℕ) (Nm : IndefNum Bs),
  RunTie T EX Tp hK O ι → (∀ j, PkgSt (T.Q.Xo (ι j)) T.Q.c) → C0 ≤ oc.C → LeafPage O → LeafSizes O → 10 ≤ Pm.CnW → 3 ≤ L.sc.x ^ (L.sc.ez / 5) → 3 ≤ L.sc.x → (D.R.k : ℝ) * L.sc.b' ≤ L.sc.b →
  DepthCond.ContentEqualsDatumContent Nm (numOf D L) ι → LeafDepthGood Nm O := by sorry
