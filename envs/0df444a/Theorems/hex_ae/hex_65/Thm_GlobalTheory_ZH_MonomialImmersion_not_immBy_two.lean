-- Prove2me | Theorems.hex_ae.hex_65.Thm_GlobalTheory_ZH_MonomialImmersion_not_immBy_two
-- name    : GlobalTheory.ZH.MonomialImmersion.not_immBy_two
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:51:39.248215+00:00
-- url     : https://prove2.me/theorems/ae65013c-7f49-5d8b-89d1-e429e24ba106
-- title:
--   Monomial Immersion: not imm By two
-- statement:
--   The Monomial Immersion construction uses the not imm By two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Degenerations/ExistsMultiplicativeGroup.lean#L433-L441
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Degenerations/ExistsMultiplicativeGroup.lean#L433-L441

import Mathlib
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_e9.hex_ee.Def_Development_AbelianVarietyTheory_Statements_LocalTrivialization_LocTrivOfRetraction
import Definitions.hex_9d.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LinCombTrivG
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_45.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ShortSquareFormIff
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_f0.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CoeffSymmSum
import Definitions.hex_d1.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsMultiplicativeGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] SplitExt.free SplitExt.finite
noncomputable section
open GlobalTheory GlobalTheory.ZH
open GlobalTheory.ZH.MonomialImmersion
variable (k : Type) [Field k] (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]

theorem GlobalTheory.ZH.MonomialImmersion.not_immBy_two : ¬ ImmBy (torusFib k ℤ).G.hom ((torusFib k ℤ).H 1)
    (fun j => torusSec k ℤ 1 (AddMonoidAlgebra.single (![0, 1] j) 1)) {(0 : Fin 2)} := by sorry
