-- Prove2me | Theorems.hex_5d.hex_04.Thm_PositivityTheory_Xgn_A_flatten_many_locFree_of_minor
-- name    : PositivityTheory.Xgn.A_flatten_many.locFree_of_minor
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:20:39.541391+00:00
-- url     : https://prove2.me/theorems/5d04889a-01bf-5f46-8bc2-149567ec014b
-- title:
--   A flatten many: loc Free of minor
-- statement:
--   The A flatten many construction uses the loc Free of minor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/XFlattenMany.lean#L52-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/XFlattenMany.lean#L52-L97

import Mathlib
import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatticeFamily
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_49.hex_fd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XChartNoethFrac
import Definitions.hex_34.hex_01.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XCoherentGens
import Definitions.hex_15.hex_43.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_X_join_model
import Definitions.hex_07.hex_d8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XFlattenMany
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg restrictChart fnField ck rootNum SameGeneric LatLE IsPull IsPullBC)
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_flatten_many
variable {O : Type} [CommRing O] {Ω : Type} [Field Ω] [Algebra O Ω]
variable {V : Type} [AddCommGroup V] [Module Ω V]

theorem PositivityTheory.Xgn.A_flatten_many.locFree_of_minor (R R₀ : Subalgebra O Ω) (h : R₀ ≤ R) {N M : ℕ} (B : Module.Basis (Fin N) Ω V)
    (v : Fin M → V) (p : Ω) (hp : p ≠ 0) (I : Fin N → Fin M) (hI : B.det (v ∘ I) ≠ 0)
    (hJ : ∀ J : Fin N → Fin M, B.det (v ∘ J) / B.det (v ∘ I) ∈ R) :
    LocFree R N (spanOver R (spanOver R₀ (Set.range fun l => p • v l) : Set V)) := by sorry
