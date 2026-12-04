-- Prove2me | Theorems.hex_c7.hex_e7.Thm_UpperTheory_V_GC_H2_galois_quotient_surjective
-- name    : UpperTheory.V.GC.H2_galois_quotient_surjective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T03:46:54.48756+00:00
-- url     : https://prove2.me/theorems/c7e76c4b-a3d7-592b-9248-e51f3a211601
-- title:
--   GC: H2 galois quotient surjective
-- statement:
--   The GC construction uses the H2 galois quotient surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisCochains/H2GaloisQuotientSurjective.lean#L50-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisCochains/H2GaloisQuotientSurjective.lean#L50-L78

import Definitions.hex_ee.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_GLinkQuot
import Definitions.hex_46.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_H2GaloisQuotientEq
import Definitions.hex_31.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_H2RightExactModL
import Definitions.hex_7d.hex_ff.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_LocEuler
import Definitions.hex_5b.hex_c2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_H2GaloisQuotientSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module UpperTheory.V UpperTheory.V.Fr UpperTheory.V.GC

theorem UpperTheory.V.GC.H2_galois_quotient_surjective :
    Hypotheses₂ → ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime], IsTotallyReal F → ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (K : Subgroup (G F Ω)) (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] [TotallyDisconnectedSpace Γ] (π : G F Ω →* Γ) (h : GLink l S K π) (k : Type) [Field k] [Finite k] [CharP k l] (M : Type) [AddCommGroup M] [Module k M] [Module.Finite k M] [TopologicalSpace M] [DiscreteTopology M] (ρ : Representation k Γ M), ContAction ρ →
    ∀ c : InfinitePlace F → G F Ω, (∀ w, IsCCAt w (c w)) → ∀ (A : S → ValuationSubring Ω), (∀ v, IsPlaceOver (A v) v.1) → Loc.H0dual (cycF F Ω l k) (ρ.comp π) = ⊥ →
    ∀ (Q : S → Type) [∀ v, AddCommGroup (Q v)] [∀ v, Module k (Q v)] [∀ v, TopologicalSpace (Q v)] [∀ v, DiscreteTopology (Q v)] (σ : ∀ v, Representation k (Dec (F := F) (A v)) (Q v)) (q : ∀ v, M →ₗ[k] Q v)
    (hq : ∀ v s m, q v (ρ ((π.comp (Dec (F := F) (A v)).subtype) s) m) = σ v s (q v m)), (∀ v, Function.Surjective (q v)) →
    finrank k (⨅ v, LinearMap.ker (compatiblePairH2 ρ (σ v) (π.comp (Dec (F := F) (A v)).subtype) (h.cont.comp continuous_subtype_val) (q v) continuous_of_discreteTopology (hq v)) : Submodule k (H2 ρ)) +
      ∑ v, finrank k (H2 (σ v)) + finrank k (H0 ρ) + finrank ℚ F * finrank k M ≤ finrank k (H1 ρ) + ∑ w, finrank k (LinearMap.ker (ρ (π (c w)) - 1)) := by sorry
