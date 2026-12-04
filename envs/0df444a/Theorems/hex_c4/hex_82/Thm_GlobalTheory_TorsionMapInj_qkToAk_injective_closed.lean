-- Prove2me | Theorems.hex_c4.hex_82.Thm_GlobalTheory_TorsionMapInj_qkToAk_injective_closed
-- name    : GlobalTheory.TorsionMapInj.qkToAk_injective_closed
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:46:44.010246+00:00
-- url     : https://prove2.me/theorems/c482d0c1-7eaa-5163-a491-2e1a1e971ce6
-- title:
--   Torsion Map Inj: qk To Ak injective closed
-- statement:
--   The Torsion Map Inj construction uses the qk To Ak injective closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/QkToAkInjectiveClosed.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/QkToAkInjectiveClosed.lean#L19-L20

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_3a.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkInjective
import Definitions.hex_c0.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditionalStatement
import Definitions.hex_b8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkInjectiveClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TorsionMapInj
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory

theorem GlobalTheory.TorsionMapInj.qkToAk_injective_closed : _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.QkToAkInjSt := by sorry
