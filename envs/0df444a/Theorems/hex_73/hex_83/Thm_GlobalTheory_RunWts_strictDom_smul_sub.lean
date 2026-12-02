-- Prove2me | Theorems.hex_73.hex_83.Thm_GlobalTheory_RunWts_strictDom_smul_sub
-- name    : GlobalTheory.RunWts.strictDom_smul_sub
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T18:15:36.162986+00:00
-- url     : https://prove2.me/theorems/73836208-15e9-5237-bad2-1c27f5df387a
-- title:
--   Run Wts: strict Dom smul sub
-- statement:
--   The Run Wts construction uses the strict Dom smul sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/ExtendByZeroStrictAntiOfPositiveGaps.lean#L87-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/ExtendByZeroStrictAntiOfPositiveGaps.lean#L87-L122

import Mathlib
import Definitions.hex_47.hex_0e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveAsm
import Definitions.hex_50.hex_59.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieUpC
import Definitions.hex_05.hex_2d.Def_Formalism_LocalToGlobal_ProjectiveLattices_SupNDataOfNonneg
import Definitions.hex_df.hex_11.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHInst
import Definitions.hex_3c.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_PhRec
import Definitions.hex_1c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NumericalConsequencesOfPins
import Definitions.hex_22.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RelabelEmbeddingsGoodBijectiveConjCompat
import Definitions.hex_63.hex_87.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_EqZeroOfHermOne
import Definitions.hex_14.hex_27.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_WeightFloorInequalities
import Definitions.hex_52.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExtendByZeroStrictAntiOfPositiveGaps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.BigRec
open GlobalTheory GlobalTheory.RunWts

theorem GlobalTheory.RunWts.strictDom_smul_sub {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
    {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ} (U : Unf Xo c σ r)
    (a z : (E →+* ℂ) × ℕ → ℕ) (hz : ∀ x, z x = 0) (n m s : ℕ) (k : U.Comp) (hs : 0 < s) (hm : m / 2 < s * (n / 2))
    (hu : ∀ τ : (U.X k).Ψ, ∀ x y, x < y → (U.X k).p0 + y < r →
      a (Function.invFun (relab c σ) τ.1, y) < a (Function.invFun (relab c σ) τ.1, x))
    (hl : ∀ τ : (U.X k).Ψ, ∀ x y, x < y → y < (U.X k).p0 →
      a (Function.invFun (relab c σ) (conjEmb τ.1), y) < a (Function.invFun (relab c σ) (conjEmb τ.1), x)) :
    ReciprocityTheory.ChartRestriction.G.AR.Inst.IsStrictDom (U.X k) (s • laU U a n k - laU U z m k) := by sorry
