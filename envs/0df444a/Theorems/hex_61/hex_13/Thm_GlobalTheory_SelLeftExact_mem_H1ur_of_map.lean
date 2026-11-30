-- Prove2me | Theorems.hex_61.hex_13.Thm_GlobalTheory_SelLeftExact_mem_H1ur_of_map
-- name    : GlobalTheory.SelLeftExact.mem_H1ur_of_map
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:49:23.556526+00:00
-- url     : https://prove2.me/theorems/61133809-42e5-5a09-b5ee-63bcc1082bd2
-- title:
--   Sel Left Exact: mem H1ur of map
-- statement:
--   The Sel Left Exact construction uses the mem H1ur of map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SelmerFunctorLeftExactTorsionCoefficients.lean#L60-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SelmerFunctorLeftExactTorsionCoefficients.lean#L60-L70

import Mathlib
import Definitions.hex_27.hex_52.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_H1MapSubgroup
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_79.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerFunctorLeftExactTorsionCoefficients
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
open GlobalTheory GlobalTheory.SelLeftExact
variable {R Γ M' M M'' : Type} [CommRing R] [Group Γ] [TopologicalSpace Γ]
  [AddCommGroup M'] [Module R M'] [TopologicalSpace M'] [DiscreteTopology M']
  [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
  [AddCommGroup M''] [Module R M''] [TopologicalSpace M''] [DiscreteTopology M'']
  (ρ' : Representation R Γ M') (ρ : Representation R Γ M) (ρ'' : Representation R Γ M'')

theorem GlobalTheory.SelLeftExact.mem_H1ur_of_map (J : Subgroup Γ) (u : M' →ₗ[R] M) (hu : ∀ g m, u (ρ' g m) = ρ g (u m))
    (hinj : Function.Injective u) (hJ : ∀ g ∈ J, ∀ m, ρ g m = m) (x : H1 ρ')
    (hx : mapH1 ρ' ρ u continuous_of_discreteTopology hu x ∈ H1ur ρ J) : x ∈ H1ur ρ' J := by sorry
