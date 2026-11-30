-- Prove2me | Theorems.hex_ca.hex_09.Thm_LevelTowerAlt_cuspW_of_conj
-- name    : LevelTowerAlt.cuspW_of_conj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:07:22.401131+00:00
-- url     : https://prove2.me/theorems/ca09f5bb-6e13-508e-90a7-6aea10a485ca
-- title:
--   Level Tower Alt: cusp W of conj
-- statement:
--   The Level Tower Alt construction uses the cusp W of conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/RiemannLatticeConjugateCusp.lean#L20-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/RiemannLatticeConjugateCusp.lean#L20-L47

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_f5.hex_6f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_EmbEquivSymmApply
import Definitions.hex_a5.hex_27.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_RiemannLatticeConjugateCusp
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
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
  {Ψ : Type} [Fintype Ψ]

theorem LevelTowerAlt.cuspW_of_conj (R R' : RiemLat E g Λ) (σ σ' : Ψ → (𝓞 E →+* ℂ))
    (h1 : ∀ I : Submodule (𝓞 E) Λ, IsIsoSub R'.form I ↔ IsIsoSub R.form I)
    (h2 : ∀ I : Submodule (𝓞 E) Λ, IsIsoSub R.form I → ∀ τ, ∀ v ∈ I, ∀ w ∈ I,
      R'.ip (proj R'.B (σ' τ) (R'.P v)) (proj R'.B (σ' τ) (R'.P w)) =
        conj (R.ip (proj R.B (σ τ) (R.P v)) (proj R.B (σ τ) (R.P w)))) : R'.cuspW σ' = R.cuspW σ := by sorry
