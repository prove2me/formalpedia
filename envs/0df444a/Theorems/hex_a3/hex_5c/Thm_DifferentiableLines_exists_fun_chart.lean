-- Prove2me | Theorems.hex_a3.hex_5c.Thm_DifferentiableLines_exists_fun_chart
-- name    : DifferentiableLines.exists_fun_chart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:03:51.268004+00:00
-- url     : https://prove2.me/theorems/a35ce149-3c25-57e3-8fcc-d733fea5180b
-- title:
--   Differentiable Lines: exists fun chart
-- statement:
--   The Differentiable Lines construction uses the exists fun chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ProjectiveValuations/OpenImmersionCompStructureEqGeneric.lean#L32-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ProjectiveValuations/OpenImmersionCompStructureEqGeneric.lean#L32-L41

import Definitions.hex_4e.hex_97.Def_Development_WeilBound_CoreStatements_ProjectiveValuations_ExistsChartFrBor
import Definitions.hex_c1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFramesOfHolPeriods
import Definitions.hex_44.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPfD
import Definitions.hex_e6.hex_3d.Def_Development_WeilBound_CoreStatements_ProjectiveValuations_OpenImmersionCompStructureEqGeneric
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.CompanionTheory.Ar.OntoDef GlobalTheory.CompHS
open GlobalTheory.CompanionTheory.Ar.HolExt
noncomputable section
open DifferentiableLines
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {r : ℕ} {σ : c.F →+* ℂ}
open Limits GlobalTheory.CxPts Filter Topology

theorem DifferentiableLines.exists_fun_chart (T : TorFlag Xo c) {a : (E →+* ℂ) × ℕ → ℕ} {n : ℕ} {f : Rul Xo c} (hf : f ∈ sec Xo c a n)
    (i : T.X.F.J) : ∃ u : Γ(T.X.YY, flagOpen T.X ⊓ T.X.F.U i), ∀ (y : GlobalTheory.CxPts (flagStr T.X) σ)
      (hz : ⊤ ≤ zOf y ⁻¹ᵁ T.X.F.U i) (Q : FrPt Xo c (CAt σ)), y ∈ ptsIn _ σ (flagOpen T.X) →
      T.X.F.ChartFr i (zOf y) hz Q → toC (evR Xo c f Q) = ev _ σ _ u y := by sorry
