-- Prove2me | Theorems.hex_79.hex_3f.Thm_GlobalTheory_CompanionTheory_Ar_SpecStalkMap_exists_cast
-- name    : GlobalTheory.CompanionTheory.Ar.SpecStalkMap.exists_cast
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:51:01.083446+00:00
-- url     : https://prove2.me/theorems/793f2cbd-6ac0-4ab4-8668-e5bb719f1553
-- title:
--   Spec Stalk Map: exists cast
-- statement:
--   The Spec Stalk Map construction uses the exists cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/TwistedGramMatricesMatch.lean#L35-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/TwistedGramMatricesMatch.lean#L35-L38

import Mathlib
import Definitions.hex_cd.hex_b2.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeComparisonCompatibility
import Definitions.hex_5d.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CodimOneGramTwistAgreeStatement
import Definitions.hex_24.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorIffStatement
import Definitions.hex_7d.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EqOfEqGenericProjectiveStatement
import Definitions.hex_4d.hex_89.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwPhiF
import Definitions.hex_0a.hex_96.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EventuallyOneTmulAdicIntegralCoords
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_1f.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LawsProved
import Definitions.hex_b4.hex_cc.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwistedGramMatricesMatch
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SpecStalkMap
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.CompanionTheory.Ar.SpecStalkMap.exists_cast {S S' : Scheme.{0}} {t' : SAB H S'} {t : SAB H S} {f f' : S' ⟶ S} (m : SABMap t' t f)
    (h : f = f') : ∃ m' : SABMap t' t f', m'.φ = m.φ := by sorry
