-- Prove2me | Theorems.hex_61.hex_f0.Thm_GlobalTheory_BoxTauLin_isMonHom_of_coord
-- name    : GlobalTheory.BoxTauLin.isMonHom_of_coord
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T14:58:09.797618+00:00
-- url     : https://prove2.me/theorems/61f096e8-77b3-5136-8323-550cd618fdea
-- title:
--   Box Tau Lin: is Mon Hom of coord
-- statement:
--   The Box Tau Lin construction uses the is Mon Hom of coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BoxTauBalOfLinear.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BoxTauBalOfLinear.lean#L13-L17

import Mathlib
import Definitions.hex_f6.hex_82.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GPowPf
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_b2.hex_94.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_TauBalPow
import Definitions.hex_b5.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BoxTauBalOfLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.BoxTauLin

theorem GlobalTheory.BoxTauLin.isMonHom_of_coord {S : Scheme.{0}} {A' A : Over S} [GrpObj A'] [GrpObj A] {n : ℕ} (p : IsPowGrp A' A n)
    (f : A ⟶ A) [IsMonHom f] (f' : A' ⟶ A') (h : ∀ i, f' ≫ p.pr i = p.pr i ≫ f) : IsMonHom f' := by sorry
