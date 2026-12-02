-- Prove2me | Theorems.hex_8e.hex_5d.Thm_UpperTheory_V_X_So_locKill
-- name    : UpperTheory.V.X.So.locKill
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:19:36.579243+00:00
-- url     : https://prove2.me/theorems/8e5d2aa3-8f2e-545a-be44-b04c933783c7
-- title:
--   So: loc Kill
-- statement:
--   The So construction uses the loc Kill property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/SoLocKill.lean#L22-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/SoLocKill.lean#L22-L145

import Definitions.hex_7d.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoDefs
import Definitions.hex_69.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoContLev
import Definitions.hex_8b.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoLevFacts
import Definitions.hex_7d.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoLocCard
import Definitions.hex_91.hex_ef.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoScal
import Definitions.hex_59.hex_b8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoDualEmb
import Definitions.hex_18.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoDecNe
import Definitions.hex_4b.hex_a1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_QoFacts
import Definitions.hex_05.hex_27.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoLocKill
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.X

theorem UpperTheory.V.X.So.locKill :
    LocalFiniteness → LocalTateDuality → LocalEulerChar → ∀ (k Ω : Type) [Field k] [NumberField k] [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω] (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] (ψ : G k Ω →* Oˣ), IsOpen (ψ.ker : Set (G k Ω)) → ∀ n : ℤ, n ≠ 0 → n ≠ 1 → ∀ (v : HeightOneSpectrum (𝓞 k)) (A : ValuationSubring Ω), IsPlaceOver A v → ((l : ℕ) : 𝓞 k) ∉ v.asIdeal → ∃ B : ℕ, ∀ (a : O) (M : Type) [AddCommGroup M] [Module O M] [TopologicalSpace M] [DiscreteTopology M] (ρ : Representation O (Dec (F := k) A) M), IsLev a ((ψ * chiO k Ω l O ^ n).comp (Dec (F := k) A).subtype) ρ → Finite (H1 ρ) ∧ Nat.card (H1 ρ) ≤ B := by sorry
