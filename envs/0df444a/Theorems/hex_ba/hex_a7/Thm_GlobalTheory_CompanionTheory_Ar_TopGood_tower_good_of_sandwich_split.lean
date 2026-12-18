-- Prove2me | Theorems.hex_ba.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_TopGood_tower_good_of_sandwich_split
-- name    : GlobalTheory.CompanionTheory.Ar.TopGood.tower_good_of_sandwich_split
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:40:36.734373+00:00
-- url     : https://prove2.me/theorems/baa76e1e-a059-5525-a8ee-dca35a485e24
-- title:
--   Top Good: tower good of sandwich split
-- statement:
--   The Top Good construction uses the tower good of sandwich split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TowerIntersectionOfSandwichSplit.lean#L27-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TowerIntersectionOfSandwichSplit.lean#L27-L46

import Mathlib
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_2e.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatUnitOfSplitRootLinesStatement
import Definitions.hex_d4.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HasReferenceOfSandwichAllPrimesStatement
import Definitions.hex_04.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootModelFlagHeightStatement
import Definitions.hex_f1.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TowerI5OfFibreInputStatement
import Definitions.hex_96.hex_73.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TowerI6OfReferenceStatement
import Definitions.hex_38.hex_31.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TowerIntersectionOfSandwichSplit
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TopGood

theorem GlobalTheory.CompanionTheory.Ar.TopGood.tower_good_of_sandwich_split : Top.Given → Flat.FlatLineGenerator → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E)
    (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (Y : Model Xo c (algebraMap (𝓞 c.F) c.F))
    [DecidableEq (CMType H)] (T : Top.RootTower (CMType H) (D.p + D.q)) (g : Top.GoodOrigin Y T)
    (II : IntersectionSystem), IsIntersectionSystem II → SplitComps Y →
    (∀ B a, ∀ p ∈ g.S B, ∃ κ, HT.IsCp p κ ∧ HT.Sandwich (g.Or B a).𝔐 p κ) → T.I5 II ∧ T.I6 II := by sorry
