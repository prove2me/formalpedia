-- Prove2me | Theorems.hex_75.hex_96.Thm_UpperTheory_V_X_So_locTors
-- name    : UpperTheory.V.X.So.locTors
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:19:38.224649+00:00
-- url     : https://prove2.me/theorems/7596384f-1bb3-53cf-afc6-ea31ac7c2b04
-- title:
--   So: loc Tors
-- statement:
--   The So construction uses the loc Tors property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/SoLocTors.lean#L8-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/SoLocTors.lean#L8-L21

import Definitions.hex_05.hex_27.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoLocKill
import Definitions.hex_18.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoDecNe
import Definitions.hex_85.hex_87.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoCobLim
import Definitions.hex_0f.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_DvrFacts
import Definitions.hex_1d.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoLocTors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.X

theorem UpperTheory.V.X.So.locTors : LocalFiniteness → LocalTateDuality → LocalEulerChar → ∀ (k Ω : Type) [Field k] [NumberField k] [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω] (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] (ψ : G k Ω →* Oˣ), IsOpen (ψ.ker : Set (G k Ω)) → ∀ n : ℤ, n ≠ 0 → n ≠ 1 → ∀ (v : HeightOneSpectrum (𝓞 k)) (A : ValuationSubring Ω), IsPlaceOver A v → ((l : ℕ) : 𝓞 k) ∉ v.asIdeal → ∀ z : G k Ω → O, Coc (ψ * chiO k Ω l O ^ n) z → Alg.AdicCont (maximalIdeal O) z → CobOn (ψ * chiO k Ω l O ^ n) z (Dec (F := k) A) := by sorry
