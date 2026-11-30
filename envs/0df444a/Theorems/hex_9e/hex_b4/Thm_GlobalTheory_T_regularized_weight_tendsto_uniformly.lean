-- Prove2me | Theorems.hex_9e.hex_b4.Thm_GlobalTheory_T_regularized_weight_tendsto_uniformly
-- name    : GlobalTheory.T.regularized_weight_tendsto_uniformly
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:14:33.978543+00:00
-- url     : https://prove2.me/theorems/9eb43ba5-84ca-5b12-b9b7-ffefdfe5b075
-- title:
--   T: regularized weight tendsto uniformly
-- statement:
--   The T construction uses the regularized weight tendsto uniformly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RegularizedWeightTendstoUniformlyStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RegularizedWeightTendstoUniformlyStatement.lean#L11-L12

import Mathlib
import Definitions.hex_75.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightTendstoUniformly
import Mathlib
import Definitions.hex_45.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PositionPot
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_27.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightTendstoUniformlyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm (levi)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.regularized_weight_tendsto_uniformly : ∀ (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (P : Ideal (ReciprocityTheory.ChartRestriction.G.Geo.MRing J)) (n : ℕ) (M : CxModel P n) (Xo : Set ((Σ k, J k) → ℂ)) (A : HermLine J) (S : LogLogRegularisationSetting M Xo A), S.IsTied → ∀ K' ⊆ S.R.Yo, IsCompact K' → TendstoUniformlyOn S.regWeight S.R.ph (𝓝[>] 0) K' := by sorry
