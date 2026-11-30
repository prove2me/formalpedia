-- Prove2me | Theorems.hex_76.hex_cf.Thm_GlobalTheory_CompanionTheory_Ar_ChartFin_finite_of_values
-- name    : GlobalTheory.CompanionTheory.Ar.ChartFin.finite_of_values
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:31:35.30927+00:00
-- url     : https://prove2.me/theorems/76cfbbc9-e76c-4f36-b313-c433e28eb32d
-- title:
--   Chart Fin: finite of values
-- statement:
--   The Chart Fin construction uses the finite of values property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DominatingModelChartCompat.lean#L124-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DominatingModelChartCompat.lean#L124-L153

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

theorem GlobalTheory.CompanionTheory.Ar.ChartFin.finite_of_values {o A B : Type} [CommRing o] [CommRing A] [CommRing B] [Algebra o Ω'] (φ : A →+* B)
    (v : A →+* Ω) (v' : B →+* Ω') (i : Ω →+* Ω') (hv' : Function.Injective v')
    (hc : ∀ a, v' (φ a) = i (v a)) (R₀ : Subalgebra o Ω') (hR : ∀ r ∈ R₀, ∃ a, i (v a) = r) (s : Finset Ω')
    (hs : ∀ t ∈ s, ∃ b, v' b = t) (hb : ∀ b, v' b ∈ Submodule.span R₀ (s : Set Ω')) : φ.Finite := by sorry
