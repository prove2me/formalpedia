-- Prove2me | Theorems.hex_b2.hex_2a.Thm_GlobalTheory_RiemConst_Jac_riemLie_eq_smul_map
-- name    : GlobalTheory.RiemConst.Jac.riemLie_eq_smul_map
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:59:07.399133+00:00
-- url     : https://prove2.me/theorems/b22af51a-68a6-5500-879f-f961a71f63d4
-- title:
--   Jac: riem Lie eq smul map
-- statement:
--   The Jac construction uses the riem Lie eq smul map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannianMeasureLieAlgebraEqSmulMapChartLebesgu.lean#L150-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannianMeasureLieAlgebraEqSmulMapChartLebesgu.lean#L150-L289

import Mathlib
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_04.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PhaseFrame
import Definitions.hex_50.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentHaarRealSUOfMap
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_NormDetStrongContragredientDomRestrictAnnihilato
import Definitions.hex_9b.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryLieAlgebraEntriesOrthonormalFrameStatement
import Definitions.hex_68.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewFamilyInnerReEqStrictLowerAddDiagImStatement
import Definitions.hex_4b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewFamilyEqOfStrictLowerOfDiagImStatement
import Definitions.hex_b1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannianMeasureLieAlgebraEqSmulMapChartLebesgu
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Filter Topology GlobalTheory.SUVol GlobalTheory.RiemConst ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.RiemConst GlobalTheory.RiemConst.Jac
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.RiemConst.Jac.riemLie_eq_smul_map (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r)
    (x : Frame X.Ψ r) (hr : 1 ≤ r) (hx : IsOrth X x) (D : ChartSp X →L[ℝ] (X.Ψ → Fin r → Fin r → ℂ))
    (hD : ∀ w : ChartSp X, D w ∈ realLie X.Ψ X.Gm ∧
      (∀ τ a b, b < a → inFrame x (D w) τ a b = nmat X w.1 τ a b) ∧
      ∀ τ a, inFrame x (D w) τ a a = Complex.I * (angles (w.2 τ) a : ℂ)) :
    Function.Injective D ∧ riemLie X.Ψ X.Gm x =
      ENNReal.ofReal (2 ^ nd X * Real.sqrt r ^ X.Ψ.card) • (volume : Measure (ChartSp X)).map D := by sorry
