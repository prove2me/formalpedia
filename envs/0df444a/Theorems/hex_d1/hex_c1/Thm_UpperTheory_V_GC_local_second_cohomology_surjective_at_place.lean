-- Prove2me | Theorems.hex_d1.hex_c1.Thm_UpperTheory_V_GC_local_second_cohomology_surjective_at_place
-- name    : UpperTheory.V.GC.local_second_cohomology_surjective_at_place
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:43:28.31504+00:00
-- url     : https://prove2.me/theorems/d1c113e4-c495-5212-b1ff-e0340fcfa3a6
-- title:
--   GC: local second cohomology surjective at place
-- statement:
--   The GC construction uses the local second cohomology surjective at place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisCochains/H2RightExactModL.lean#L103-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisCochains/H2RightExactModL.lean#L103-L117

import Definitions.hex_ee.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_GLinkQuot
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_31.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_H2RightExactModL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module UpperTheory.V UpperTheory.V.Fr UpperTheory.V.GC

theorem UpperTheory.V.GC.local_second_cohomology_surjective_at_place :
    LocalFiniteness → ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime] (v : HeightOneSpectrum (𝓞 F)) (A : ValuationSubring Ω), IsPlaceOver A v → ∀ (k : Type) [Field k] [Finite k] [CharP k l] (M : Type) [AddCommGroup M] [Module k M] [Module.Finite k M] [TopologicalSpace M] [DiscreteTopology M] (Q : Type) [AddCommGroup Q] [Module k Q] [TopologicalSpace Q] [DiscreteTopology Q]
    (ρ : Representation k (Dec (F := F) A) M) (σ : Representation k (Dec (F := F) A) Q), ContAction ρ → ∀ (q : M →ₗ[k] Q) (hq : ∀ s m, q (ρ s m) = σ s (q m)), Function.Surjective q →
    Function.Surjective (mapH2 ρ σ q continuous_of_discreteTopology hq) := by sorry
