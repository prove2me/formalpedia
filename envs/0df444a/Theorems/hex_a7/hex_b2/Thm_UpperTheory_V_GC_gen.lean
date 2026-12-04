-- Prove2me | Theorems.hex_a7.hex_b2.Thm_UpperTheory_V_GC_gen
-- name    : UpperTheory.V.GC.gen
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:42:59.869486+00:00
-- url     : https://prove2.me/theorems/a7b2e30d-b372-5352-ba57-55a4646aee5c
-- title:
--   GC: gen
-- statement:
--   The GC construction uses the gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisCochains/ToZModEqOne.lean#L19-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisCochains/ToZModEqOne.lean#L19-L68

import Definitions.hex_ee.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_GLinkQuot
import Definitions.hex_18.hex_ca.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_GenDec
import Definitions.hex_a1.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_ToZModEqOne
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module UpperTheory.V UpperTheory.V.Fr UpperTheory.V.GC

theorem UpperTheory.V.GC.gen :
    Hypotheses₂ → ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime] (k : Type) [Field k] [CharP k l] (Φ : Fr.Frame l k) (S : Finset (HeightOneSpectrum (𝓞 F))) (K : Subgroup (G F Ω)) (π : G F Ω →* Φ.Γ) (ι : ∀ v, Φ.Gv v →* G F Ω) (A : Φ.V → ValuationSubring Ω) (pl : Φ.V → HeightOneSpectrum (𝓞 F)) (e : Φ.Inf ≃ InfinitePlace F) (c : Φ.Inf → G F Ω), FLink l Φ S K π ι A pl e c → (∀ v, ∃ s, Φ.om k (Φ.loc v s) ≠ 1) → ∀ v, ∃ (u : Fin (Φ.dv v) → Φ.Gv v) (a₀ : Fin (Φ.dv v)), (∀ a, u a ∈ Φ.Iv v ∧ Φ.Ψ (Φ.loc v (u a)) = 1) ∧ (∀ a, a ≠ a₀ → u a ∈ Φ.Nv v) ∧
    ∀ (B : Type) [CommGroup B] [Finite B], IsPGroup l B → ∀ χ : Φ.Gv v →* B, IsOpen (χ.ker : Set (Φ.Gv v)) → (∀ a, χ (u a) = 1) → ∀ g ∈ Φ.Iv v, χ g = 1 := by sorry
