-- Prove2me | Theorems.hex_4f.hex_30.Thm_UpperTheory_V_GC_tameEq
-- name    : UpperTheory.V.GC.tameEq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:05:25.235525+00:00
-- url     : https://prove2.me/theorems/4f30f3c4-e649-5d95-9b7e-09ac37725b52
-- title:
--   GC: tame Eq
-- statement:
--   The GC construction uses the tame Eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisCochains/TameEq.lean#L117-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisCochains/TameEq.lean#L117-L188

import Definitions.hex_ee.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_GLinkQuot
import Definitions.hex_eb.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_IsClosedOfClosedFiniteIndex
import Definitions.hex_33.hex_17.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_DecZhat
import Definitions.hex_7d.hex_ff.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_LocEuler
import Definitions.hex_53.hex_b8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcUrIndex
import Definitions.hex_46.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcUrAbs
import Definitions.hex_15.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_Places
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Definitions.hex_2a.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_TameEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module UpperTheory.V UpperTheory.V.Fr UpperTheory.V.GC
open Formalism.GaloisCohomology

theorem UpperTheory.V.GC.tameEq :
    LocalFiniteness → LocalTateDuality → LocalEulerChar → ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime] (v : HeightOneSpectrum (𝓞 F)) (A : ValuationSubring Ω), IsPlaceOver A v → ((l : ℕ) : 𝓞 F) ∉ v.asIdeal → ∀ (K : Subgroup (G F Ω)) [K.Normal], IsOpen (K : Set (G F Ω)) → ¬ l ∣ K.index →
    ∀ (k : Type) [Field k] [Finite k] [CharP k l] (M : Type) [AddCommGroup M] [Module k M] [Module.Finite k M] [TopologicalSpace M] [DiscreteTopology M] (ρ : Representation k (G F Ω) M), ContAction ρ → (∀ g ∈ Ine (F := F) A ⊓ K, ρ g = 1) →
    Module.Finite k (eqHom ρ (Dec (F := F) A) (Ine (F := F) A ⊓ K)) ∧ finrank k (eqHom ρ (Dec (F := F) A) (Ine (F := F) A ⊓ K)) = finrank k (H2 (ρ.comp (Dec (F := F) A).subtype)) := by sorry
