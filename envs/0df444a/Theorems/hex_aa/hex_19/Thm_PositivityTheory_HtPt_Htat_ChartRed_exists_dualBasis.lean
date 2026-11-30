-- Prove2me | Theorems.hex_aa.hex_19.Thm_PositivityTheory_HtPt_Htat_ChartRed_exists_dualBasis
-- name    : PositivityTheory.HtPt.Htat.ChartRed.exists_dualBasis
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:47:56.559161+00:00
-- url     : https://prove2.me/theorems/aa19dd72-f60c-5487-bbe7-3b4391da7191
-- title:
--   Chart Red: exists dual Basis
-- statement:
--   The Chart Red construction uses the exists dual Basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HtatRed.lean#L43-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HtatRed.lean#L43-L46

import Mathlib
import Definitions.hex_15.hex_82.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHtBc
import Definitions.hex_05.hex_8a.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLieBc
import Definitions.hex_12.hex_9c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLieIso
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_1d.hex_60.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HTChartExists
import Definitions.hex_e4.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_TwoWeightEqOneAddRoot
import Definitions.hex_8e.hex_ea.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsLast
import Definitions.hex_f1.hex_c5.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatRed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Htat PositivityTheory.HtPt.Htat.ChartRed
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
  {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N] [Module A N] [IsScalarTower A B N]
  {g : M →ₗ[A] N}

theorem PositivityTheory.HtPt.Htat.ChartRed.exists_dualBasis (A M : Type) [CommRing A] [AddCommGroup M] [Module A M] [Module.Finite A M]
    [Module.Projective A M] :
    ∃ (n : ℕ) (e : Fin n → M) (f : Fin n → Module.Dual A M), ∀ m, ∑ i, f i m • e i = m := by sorry
