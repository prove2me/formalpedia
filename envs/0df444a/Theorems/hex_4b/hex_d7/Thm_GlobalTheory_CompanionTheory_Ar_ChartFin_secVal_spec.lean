-- Prove2me | Theorems.hex_4b.hex_d7.Thm_GlobalTheory_CompanionTheory_Ar_ChartFin_secVal_spec
-- name    : GlobalTheory.CompanionTheory.Ar.ChartFin.secVal_spec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:31:45.350377+00:00
-- url     : https://prove2.me/theorems/4bd79e70-4868-4310-b758-a563824ef8c5
-- title:
--   Chart Fin: sec Val spec
-- statement:
--   The Chart Fin construction uses the sec Val spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DominatingModelChartCompat.lean#L90-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DominatingModelChartCompat.lean#L90-L115

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_85.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominatingModelChartCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ChartFin
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField TopologicalSpace
variable {X X' : Scheme.{0}} {Ω Ω' : Type} [Field Ω] [Field Ω']
set_option backward.isDefEq.respectTransparency false

theorem GlobalTheory.CompanionTheory.Ar.ChartFin.secVal_spec (ξ : Spec (CommRingCat.of Ω) ⟶ X) (i : Ω →+* Ω') (U : X.Opens)
    (h : genPt (Spec.map (CommRingCat.ofHom i) ≫ ξ) ∈ U) (h' : genPt ξ ∈ U) (s : Γ(X, U)) :
    secVal (Spec.map (CommRingCat.ofHom i) ≫ ξ) U h s = i (secVal ξ U h' s) := by sorry
