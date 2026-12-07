-- Prove2me | Theorems.hex_b3.hex_c7.Thm_GlobalTheory_RawThetaSup_half_sup_at_ortho
-- name    : GlobalTheory.RawThetaSup.half_sup_at_ortho
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:03:04.415055+00:00
-- url     : https://prove2.me/theorems/b3c72236-d5f8-57c8-a973-c836fcfe589b
-- title:
--   Raw Theta Sup: half sup at ortho
-- statement:
--   The Raw Theta Sup construction uses the half sup at ortho property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FirstMinAtHalfMax.lean#L171-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FirstMinAtHalfMax.lean#L171-L207

import Mathlib
import Definitions.hex_46.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifOfSpaceEq
import Definitions.hex_38.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSelfDualDataTransvectionPrincipalLevel
import Definitions.hex_2d.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedFrameSumPositive
import Definitions.hex_74.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MaxBoundPf
import Definitions.hex_d3.hex_dc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FinrankRieszBounds
import Definitions.hex_fc.hex_64.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajorantConjugateTransfer
import Definitions.hex_e7.hex_56.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_FirstMinimumInvariantContinuousPos
import Definitions.hex_d3.hex_b0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_SupAtUnit
import Definitions.hex_85.hex_54.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_UnitaryDatumNumbersForSupBounds
import Definitions.hex_b4.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstMinAtHalfMax
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.Theta Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.LevGeo
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.RawThetaSup
variable {D : D7} {j : ℕ} {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} {l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {U : ∀ σ : c.F →+* ℂ, Unf Xo c σ D.R.r}
  {dict : ∀ σ : c.F →+* ℂ, GA D (D.sp.W j) → Σ k, Frame ((U σ).X k).Ψ D.R.r}

theorem GlobalTheory.RawThetaSup.half_sup_at_ortho (hLw : Laws D j Xo c U dict) {σ : c.F →+* ℂ} (hσ : GoodEmb c σ)
    (la : ∀ k, Wt ((U σ).X k).Ψ D.R.r) {w : ℝ} (hw0 : 0 < w) (hw : ∀ k, (∑ τ, ((U σ).X k).spread (la k) τ) ≤ w)
    (hχ : ∀ k, ∀ γ ∈ ((U σ).X k).Γ, ((U σ).X k).χ (la k) γ = 1) {P : FDSec (U σ).X} (hP : P ∈ holSub (U σ).X la)
    (hpos : 0 < supN (U σ).X la P) :
    ∃ (k : (U σ).Comp) (xf : ((U σ).X k).dom), ((U σ).X k).IsOrtho xf.1 ∧ supN (U σ).X la P ≤ 2 * ‖P k xf.1‖ ∧
      2 * epsLev D.host.E D.host.d l.M w / rdE D.host.E ^ 2 ≤ ((U σ).X k).firstMinimumSq xf.1 := by sorry
