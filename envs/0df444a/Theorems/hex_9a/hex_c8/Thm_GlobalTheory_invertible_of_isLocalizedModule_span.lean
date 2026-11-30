-- Prove2me | Theorems.hex_9a.hex_c8.Thm_GlobalTheory_invertible_of_isLocalizedModule_span
-- name    : GlobalTheory.invertible_of_isLocalizedModule_span
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:58:18.459487+00:00
-- url     : https://prove2.me/theorems/9ac89b58-7c6f-4c60-b85c-49bd3aeeff34
-- title:
--   Global Theory: invertible of is Localized Module span
-- statement:
--   The Global Theory construction uses the invertible of is Localized Module span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ExistsIsGenOfUniqueFactorizationMonoid.lean#L16-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ExistsIsGenOfUniqueFactorizationMonoid.lean#L16-L47

import Mathlib
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_b7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsQuasicoherentOfForallExistsAffine
import Definitions.hex_0d.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsUnitSmulEqOfBijectiveToSpanSingleton
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory

theorem GlobalTheory.invertible_of_isLocalizedModule_span {A M : Type*} [CommRing A] [AddCommGroup M]
    [Module A M] (s : Set A) (hs : Ideal.span s = ⊤) (B : s → Type*) [∀ r, CommRing (B r)]
    [∀ r, Algebra A (B r)] [∀ r : s, IsLocalization.Away r.1 (B r)] (N : s → Type*)
    [∀ r, AddCommGroup (N r)] [∀ r, Module A (N r)] [∀ r, Module (B r) (N r)]
    [∀ r, IsScalarTower A (B r) (N r)] (j : ∀ r, M →ₗ[A] N r)
    [∀ r : s, IsLocalizedModule.Away r.1 (j r)] (h : ∀ r, Module.Invertible (B r) (N r)) :
    Module.Invertible A M := by sorry
