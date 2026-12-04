-- Prove2me | Theorems.hex_78.hex_80.Thm_UpperTheory_V_GC_locEuler
-- name    : UpperTheory.V.GC.locEuler
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:22:31.867662+00:00
-- url     : https://prove2.me/theorems/788084fb-182f-5f58-9f1e-6ec76cbfe977
-- title:
--   GC: loc Euler
-- statement:
--   The GC construction uses the loc Euler property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisCochains/LocEuler.lean#L68-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisCochains/LocEuler.lean#L68-L121

import Definitions.hex_ee.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_GLinkQuot
import Definitions.hex_7d.hex_ff.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_LocEuler
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module UpperTheory.V UpperTheory.V.Fr UpperTheory.V.GC

theorem UpperTheory.V.GC.locEuler :
    LocalFiniteness → LocalTateDuality → LocalEulerChar → ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime] (v : HeightOneSpectrum (𝓞 F)) (A : ValuationSubring Ω), IsPlaceOver A v → ∀ (k : Type) [Field k] [Finite k] [CharP k l] (M : Type) [AddCommGroup M] [Module k M] [Module.Finite k M] [TopologicalSpace M] [DiscreteTopology M] (ρ : Representation k (Dec (F := F) A) M), ContAction ρ →
    Module.Finite k (H1 ρ) ∧ Module.Finite k (H2 ρ) ∧ (((l : ℕ) : 𝓞 F) ∈ v.asIdeal → finrank k (H1 ρ) = finrank k (H0 ρ) + finrank k (H2 ρ) + locDeg v * finrank k M) ∧
    (((l : ℕ) : 𝓞 F) ∉ v.asIdeal → finrank k (H1 ρ) = finrank k (H0 ρ) + finrank k (H2 ρ)) ∧ finrank k (H2 ρ) = finrank k (Loc.H0dual ((cycF F Ω l k).comp (Dec (F := F) A).subtype) ρ) := by sorry
