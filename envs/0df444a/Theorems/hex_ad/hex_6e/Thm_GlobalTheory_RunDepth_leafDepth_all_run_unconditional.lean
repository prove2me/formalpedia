-- Prove2me | Theorems.hex_ad.hex_6e.Thm_GlobalTheory_RunDepth_leafDepth_all_run_unconditional
-- name    : GlobalTheory.RunDepth.leafDepth_all_run_unconditional
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:24:41.439996+00:00
-- url     : https://prove2.me/theorems/ad6ebf0a-ca58-522b-9832-c4187c1e0965
-- title:
--   Run Depth: leaf Depth all run unconditional
-- statement:
--   The Run Depth construction uses the leaf Depth all run unconditional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/LeafDepthAllRunUnconditional.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/LeafDepthAllRunUnconditional.lean#L15-L17

import Mathlib
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmQuadraticFormEqAlternatingForm
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_d6.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LeafDepthAllRun
import Definitions.hex_85.hex_49.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ColengthBoundSplitPlaceChart
import Definitions.hex_51.hex_89.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_HodgeTateInclusionChartCharacters
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_UnramifiedCompanionChartCharacters
import Definitions.hex_ac.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_LeafDepthAllRunUnconditional
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.DIV Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.Indef.Tree.DepthCond Formalism.DivisionValues Formalism.EigenvalueLevelCeiling
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff)
open ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF (AvFSt HTFSt UpFSt)
open GlobalTheory.RunDepth GlobalTheory.CharDepth
set_option maxHeartbeats 4000000

theorem GlobalTheory.RunDepth.leafDepth_all_run_unconditional : ∃ C0 : ℝ, ∀ (D : D7) (L : SizeData₂ D) (Pm : ParameterChoice' D L) (Tp : ParamsT D L Pm) (hK : DV.KapDef D) (T : Core D) (EX : ErrX D) [StarRing (𝓞 D.host.E)] (K : Type) [Field K] [NumberField K] [StarRing K] [Algebra (𝓞 T.Q.c.F) (𝓞 K)] [Algebra.IsIntegral (𝓞 T.Q.c.F) (𝓞 K)] [Algebra (𝓞 D.host.E) K] (Bs : DefBase K) (Df : DefSide Bs) (S : IndefData Df) (P : Type) [Group P] [Finite P] (oc : OnConst) (O : OnObj S P oc) (ι : Bs.J → ℕ) (N : IndefNum Bs), LawsM T → RunTie T EX Tp hK O ι → LeafPage O → LeafSizes O → 3 ≤ L.sc.x → (D.R.k : ℝ) * L.sc.b' ≤ L.sc.b → ContentEqualsDatumContent N (numOf D L) ι → C0 ≤ oc.C → 10 ≤ Pm.CnW → 3 ≤ L.sc.x ^ (L.sc.ez / 5) → LeafDepthGood N O ∧ LeafDepthRam N O ∧ LeafDepth2 N O ∧ LeafDepthLevel N O := by sorry
