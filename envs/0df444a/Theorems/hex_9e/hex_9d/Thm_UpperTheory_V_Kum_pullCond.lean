-- Prove2me | Theorems.hex_9e.hex_9d.Thm_UpperTheory_V_Kum_pullCond
-- name    : UpperTheory.V.Kum.pullCond
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:00:02.359438+00:00
-- url     : https://prove2.me/theorems/9e9dfe37-82b2-5c56-a012-63da6fbfe42f
-- title:
--   Kum: pull Cond
-- statement:
--   The Kum construction uses the pull Cond property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/KummerTheory/PullCond.lean#L7-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/KummerTheory/PullCond.lean#L7-L27

import Definitions.hex_c2.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ClPullApply
import Definitions.hex_d6.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ArtConj
import Definitions.hex_b9.hex_c2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ArtSurj
import Definitions.hex_dc.hex_a8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_PullCond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum

theorem UpperTheory.V.Kum.pullCond :
    ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (K : Type) [Field K] [NumberField K] [Algebra F K] [Algebra K Ω] [IsScalarTower F K Ω] [IsAlgClosure K Ω] (U : Subgroup (G F Ω)) (hU : U ≤ galOf F K Ω) (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (τ : K ≃+* K) (σ : Ω ≃+* Ω) (T : M →ₗ[R] M) (θ : ClassGroup (𝓞 K) → M), galOf F K Ω ≤ U → IsLift τ σ → (θ ∈ clCond K σ T ↔ clPull K hU R M θ ∈ conjCond U σ T) := by sorry
