-- Prove2me | Theorems.hex_be.hex_56.Thm_GlobalTheory_T_abelianVariety_isProjectiveOverRingByCharts
-- name    : GlobalTheory.T.abelianVariety_isProjectiveOverRingByCharts
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:08:56.256554+00:00
-- url     : https://prove2.me/theorems/be56c0b0-b1a6-52ca-9929-a56aeec93d93
-- title:
--   T: abelian Variety is Projective Over Ring By Charts
-- statement:
--   The T construction uses the abelian Variety is Projective Over Ring By Charts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianVarietyIsProjectiveOverRingByChartsStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianVarietyIsProjectiveOverRingByChartsStatement.lean#L11-L12

import Mathlib
import Definitions.hex_f5.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyIsProjectiveOverRingByCharts
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_be.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyIsProjectiveOverRingByChartsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.abelianVariety_isProjectiveOverRingByCharts : ∀ (K : Type) [Field K] (A : Over (Sp K)) [GrpObj A], IsAbelianScheme A → GlobalTheory.AbLaw.IsProjBy A.hom := by sorry
