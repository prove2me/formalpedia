-- Prove2me | Theorems.hex_8b.hex_b2.Thm_PositivityTheory_Xj6_PeriodIn_exists_complex_point
-- name    : PositivityTheory.Xj6.PeriodIn.exists_complex_point
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:38:05.250641+00:00
-- url     : https://prove2.me/theorems/8bb2b65d-8f92-55f9-9382-fd0320f0c4f8
-- title:
--   Period In: exists complex point
-- statement:
--   The Period In construction uses the exists complex point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ComplexPeriods/ComplexPointPeriods/PeriodPos.lean#L15-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ComplexPeriods/ComplexPointPeriods/PeriodPos.lean#L15-L30

import Mathlib
import Definitions.hex_b8.hex_e2.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HasBareNormDisc
import Definitions.hex_a5.hex_80.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexUniformisationHolds
import Definitions.hex_67.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNumberFieldPoint
import Definitions.hex_39.hex_bd.Def_Development_AbelianVarietyTheory_Statements_HyperbolicHypotheses_HypothesesInhabitedHyperbolic
import Definitions.hex_c1.hex_4d.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_LocallyQuasiFiniteSpMap
import Definitions.hex_21.hex_ef.Def_Development_WeilBound_CoreStatements_ComplexPeriods_ComplexPointPeriods_PeriodPos
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Br
open PositivityTheory PositivityTheory.Xj6 PositivityTheory.Xj6.PeriodIn
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l}

theorem PositivityTheory.Xj6.PeriodIn.exists_complex_point {U : Set (Xo.XF c)} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ y : Sp ℂ ⟶ Xo.XF c, y ≫ pullback.snd _ _ = spMap (algebraMap c.F ℂ) ∧ ∀ z, y z ∈ U := by sorry
