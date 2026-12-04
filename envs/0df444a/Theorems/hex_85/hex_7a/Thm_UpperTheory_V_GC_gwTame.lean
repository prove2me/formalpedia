-- Prove2me | Theorems.hex_85.hex_7a.Thm_UpperTheory_V_GC_gwTame
-- name    : UpperTheory.V.GC.gwTame
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:42:46.71622+00:00
-- url     : https://prove2.me/theorems/857a5496-f34b-55b8-b006-99c567e3b985
-- title:
--   GC: gw Tame
-- statement:
--   The GC construction uses the gw Tame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisCochains/GwTame.lean#L98-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisCochains/GwTame.lean#L98-L183

import Definitions.hex_ee.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_GLinkQuot
import Definitions.hex_7d.hex_ff.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_LocEuler
import Definitions.hex_2a.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_TameEq
import Definitions.hex_eb.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_IsClosedOfClosedFiniteIndex
import Definitions.hex_33.hex_17.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_DecZhat
import Definitions.hex_8c.hex_61.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_GwTame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module UpperTheory.V UpperTheory.V.Fr UpperTheory.V.GC
open scoped Classical

theorem UpperTheory.V.GC.gwTame (P : Hypotheses₂) {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ)
    [Fact l.Prime] (hl : l ≠ 2) (S S' : Finset (HeightOneSpectrum (𝓞 F))) (hS : ContainsAbove S l) (hS' : ContainsAbove S' l)
    (A : S' → ValuationSubring Ω) (hA : ∀ v, IsPlaceOver (A v) v.1) (K : Subgroup (G F Ω)) [K.Normal]
    (ho : IsOpen (K : Set (G F Ω))) (hi : ¬ l ∣ K.index) (M : Type) [AddCommGroup M] [Module (ZMod (l ^ 1)) M] [Finite M]
    [TopologicalSpace M] [DiscreteTopology M]
    (ρ : Representation (ZMod (l ^ 1)) (GS Ω (S' : Set (HeightOneSpectrum (𝓞 F)))) M) (hρ : ContAction ρ)
    (μ : GS Ω (S' : Set (HeightOneSpectrum (𝓞 F))) →* (ZMod (l ^ 1))ˣ) (hμ : μ.comp (toGS Ω _) = cycMod F Ω l 1)
    (hK : ∀ g ∈ K, ρ (toGS Ω _ g) = 1 ∧ μ (toGS Ω _ g) = 1) (c : InfinitePlace F → G F Ω) (hc : ∀ w, IsCCAt w (c w))
    (X : Type) (f : X → Z1 (twDual μ ρ))
    (hf : Function.Injective fun x => (Submodule.Quotient.mk (f x) : H1 (twDual μ ρ)))
    (hf' : ∀ x (q : S'), q.1 ∉ S → ∀ g ∈ Ine (F := F) (A q) ⊓ K, (f x).1 (toGS Ω _ g) = 0) :
    Finite X ∧ Nat.card X ≤
      Nat.card {y : H1 ρ // ∃ z : Z1 ρ, Submodule.Quotient.mk z = y ∧
        ∀ v : S', ∀ g ∈ Ine (F := F) (A v) ⊓ K, z.1 (toGS Ω _ g) = 0} * Nat.card (H0 (twDual μ ρ)) *
      (∏ v : S', if v.1 ∈ S then Nat.card (H0 (ρ.comp (locFam S' A v))) else 1) * archH0Card S' ρ c := by sorry
