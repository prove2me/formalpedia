-- Prove2me | Theorems.hex_5f.hex_3d.Thm_LevelTowerAlt_Val_abPart_principal
-- name    : LevelTowerAlt.Val.abPart_principal
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T14:05:05.616471+00:00
-- url     : https://prove2.me/theorems/5f3dcb59-6b5d-5342-9bce-ca21f2758666
-- title:
--   Val: ab Part principal
-- statement:
--   The Val construction uses the ab Part principal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ExistsSeqCover.lean#L16-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ExistsSeqCover.lean#L16-L26

import Mathlib
import Definitions.hex_dc.hex_86.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_CentreIdent
import Definitions.hex_02.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PeriodDecompositionNearBoundaryStatement
import Definitions.hex_a2.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BoundaryChartLieModelExistsStatement
import Definitions.hex_28.hex_dc.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsSeqCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open LevelTowerAlt LevelTowerAlt.Val
open GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.QuotLoc GlobalTheory.UU GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree
open GroundTheory.Heights₂.Heights.Regular (logCover expCover)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {σ₀ : KA l →+* ℂ} {n a : ℕ}

theorem LevelTowerAlt.Val.abPart_principal (C : Flat.BdryChart Xo σ₀ n a) {z : Fin n → ℂ} (hz : z ∈ Metric.ball (0 : Fin n → ℂ) 1)
    (P : AbPart C.t (spMap (C.ψ z))) : IsPrincipal P.tB := by sorry
