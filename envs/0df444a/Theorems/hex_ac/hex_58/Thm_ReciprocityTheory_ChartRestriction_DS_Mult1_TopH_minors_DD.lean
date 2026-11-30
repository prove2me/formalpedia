-- Prove2me | Theorems.hex_ac.hex_58.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_minors_DD
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.TopH.minors_DD
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:55:12.710889+00:00
-- url     : https://prove2.me/theorems/ac58ad6d-fac3-516f-80a2-c18fcae89be0
-- title:
--   Top H: minors DD
-- statement:
--   The Top H construction uses the minors DD property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/SepMinors.lean#L112-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/SepMinors.lean#L112-L190

import Definitions.hex_ef.hex_93.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HalfRatioLeSegmentBaseOfStd
import Definitions.hex_c1.hex_b0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_IsTestGTranslate
import Definitions.hex_69.hex_ee.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_DerivSmulConstAll
import Definitions.hex_f6.hex_92.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_CoefficientIntegralPointwise
import Definitions.hex_1a.hex_fe.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HsInnerSmulSmul
import Definitions.hex_b0.hex_23.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StCut4
import Definitions.hex_bf.hex_cb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_SepMinors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1
variable {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.TopH.minors_DD (hIn : UnitaryGroupStructuralFacts) (hXi : XiExists) (hSm : StSmooth) (h0cut : StCut0) (h1p : StCut1p)
    (h2 : StCut2) (h3 : StCut3) (h4cut : StCut4) (hBI : StBetaInf) (hSB : StSymBeta) (h4c : StInvCC)
    (hInv : StInvGroup) (hD1 : StBeEquiv) (h0 : StSchurG) (h1 : StPairs) (h1' : StBeConv) (hW : StSchurW)
    (hF : StFrame) (h9g : StDichoG) (h9w : StDichoW) (h10 : StMixed)
    (D : RealPlaceData k r Wp Wp) (X : SigData k r) (hD : IsDiag D) (hX : SqIntG D X) (ha : aM k r ≤ X.a) :
    ∀ u₁ ∈ DDinf D X, ∀ u₂ ∈ DDinf D X, ∀ u₃ ∈ DDinf D X, ∀ u₄ ∈ DDinf D X, ∀ e₁ e₂ e₃ e₄ : Wp,
      Mn D X u₁ u₂ u₃ u₄ e₁ e₂ e₃ e₄ = 0 := by sorry
