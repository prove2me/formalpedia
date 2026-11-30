-- Prove2me | Theorems.hex_5e.hex_18.Thm_GlobalTheory_CM_Indep_iSupIndep_of_sum_le
-- name    : GlobalTheory.CM.Indep.iSupIndep_of_sum_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:50:54.357329+00:00
-- url     : https://prove2.me/theorems/5e18ea60-0a80-50e8-9536-fba9a2436a70
-- title:
--   Indep: i Sup Indep of sum le
-- statement:
--   The Indep construction uses the i Sup Indep of sum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/InjectiveOfSumEq.lean#L27-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/InjectiveOfSumEq.lean#L27-L36

import Mathlib
import Definitions.hex_fb.hex_eb.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_ConclusionsAtIdentity
import Definitions.hex_fc.hex_56.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IntegralTangentVectorCoordinates
import Definitions.hex_30.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieAlgebraEigenDecompositionCMSignatureStatement
import Definitions.hex_15.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ISupRangeDifferentialEqTopOfJointlyOntoStatement
import Definitions.hex_67.hex_74.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_InjectiveOfSumEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.Indep
variable {K V J : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype J]

theorem GlobalTheory.CM.Indep.iSupIndep_of_sum_le {N : J → Submodule K V} (h : ⨆ i, N i = ⊤)
    (hd : ∑ i, Module.finrank K (N i) ≤ Module.finrank K V) : iSupIndep N := by sorry
