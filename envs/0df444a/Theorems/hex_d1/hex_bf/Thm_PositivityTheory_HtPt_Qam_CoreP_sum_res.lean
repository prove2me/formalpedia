-- Prove2me | Theorems.hex_d1.hex_bf.Thm_PositivityTheory_HtPt_Qam_CoreP_sum_res
-- name    : PositivityTheory.HtPt.Qam.CoreP.sum_res
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T15:57:20.707348+00:00
-- url     : https://prove2.me/theorems/d1bf195c-a685-5c6b-9c80-7dcd59634cdf
-- title:
--   Core P: sum res
-- statement:
--   The Core P construction uses the sum res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/QamCore.lean#L99-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/QamCore.lean#L99-L109

import Mathlib
import Definitions.hex_59.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TranslDiffEq
import Definitions.hex_61.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArtinSchreierCocycleRootStatement
import Definitions.hex_9b.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineBundleCocyclePullbackTransformStatement
import Definitions.hex_e0.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TruncatedExpansionPthPowerCoeffStatement
import Definitions.hex_cf.hex_73.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ZeroSectionSurjectiveStatement
import Definitions.hex_b9.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PowerSeriesExpansionInDeltaUniqueStatement
import Definitions.hex_e9.hex_be.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_QamCore
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Coc
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Qam PositivityTheory.HtPt.Qam.CoreP
variable {X0 : Scheme.{0}} (G : Over X0) {k : Type} [Field k] (x : Sp k ⟶ X0)

theorem PositivityTheory.HtPt.Qam.CoreP.sum_res (m : ℕ) {W W' : (pullback G.hom x).Opens} (h : W' ≤ W) (h' : prZ G x m ⁻¹ᵁ W' ≤ prZ G x m ⁻¹ᵁ W)
    (c : Fin (m + 1) → Γ(pullback G.hom x, W)) :
    ((Ym G x m).presheaf.map (homOfLE h').op).hom (∑ i, ((prZ G x m).app W).hom (c i) * dltOn G x m _ ^ (i : ℕ)) =
      ∑ i, ((prZ G x m).app W').hom (((pullback G.hom x).presheaf.map (homOfLE h).op).hom (c i)) *
        dltOn G x m _ ^ (i : ℕ) := by sorry
