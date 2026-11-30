-- Prove2me | Theorems.hex_6d.hex_31.Thm_LevelTowerAlt_isCusp_map
-- name    : LevelTowerAlt.isCusp_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:31:27.593137+00:00
-- url     : https://prove2.me/theorems/6d319607-27b0-5174-854b-5883faef76f6
-- title:
--   Level Tower Alt: is Cusp map
-- statement:
--   The Level Tower Alt construction uses the is Cusp map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/RiemannLatticeIsometryTransport.lean#L63-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/RiemannLatticeIsometryTransport.lean#L63-L79

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_5c.hex_98.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_FiniteOfTorsion
import Definitions.hex_1d.hex_c3.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_RiemannLatticeIsometryTransport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
noncomputable section
open LevelTowerAlt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g g' : ℕ} {Λ Λ' : Type} [AddCommGroup Λ]
  [Module (𝓞 E) Λ] [AddCommGroup Λ'] [Module (𝓞 E) Λ'] {Ψ : Type} [Fintype Ψ]
  (R : RiemLat E g Λ) (R' : RiemLat E g' Λ') (φ : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g' → ℂ))

theorem LevelTowerAlt.isCusp_map (h2 : ∀ x y, R'.ip (φ x) (φ y) = R.ip x y) (α : Λ ≃ₗ[𝓞 E] Λ')
    (hα : ∀ v, R'.P (α v) = φ (R.P v)) (I : Submodule (𝓞 E) Λ) :
    R'.IsCusp (I.map α.toLinearMap) ↔ R.IsCusp I := by sorry
