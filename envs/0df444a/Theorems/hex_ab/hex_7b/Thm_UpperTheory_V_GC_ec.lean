-- Prove2me | Theorems.hex_ab.hex_7b.Thm_UpperTheory_V_GC_ec
-- name    : UpperTheory.V.GC.ec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:42:40.455695+00:00
-- url     : https://prove2.me/theorems/ab7b898d-afc4-588b-b148-d1b5382cd87a
-- title:
--   GC: ec
-- statement:
--   The GC construction uses the ec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisCochains/ResH1SurjectiveOfIsomorphism.lean#L84-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisCochains/ResH1SurjectiveOfIsomorphism.lean#L84-L179

import Definitions.hex_ee.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_GLinkQuot
import Definitions.hex_c5.hex_c1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_ConeCount
import Definitions.hex_46.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_H2GaloisQuotientEq
import Definitions.hex_5b.hex_c2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_H2GaloisQuotientSurjective
import Definitions.hex_7d.hex_ff.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_LocEuler
import Definitions.hex_97.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_ResH1SurjectiveOfIsomorphism
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module UpperTheory.V UpperTheory.V.Fr UpperTheory.V.GC

theorem UpperTheory.V.GC.ec :
    Hypotheses₂ → ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime] (k : Type) [Field k] [CharP k l] (Φ : Fr.Frame l k) (S : Finset (HeightOneSpectrum (𝓞 F))) (K : Subgroup (G F Ω)) (π : G F Ω →* Φ.Γ) (ι : ∀ v, Φ.Gv v →* G F Ω) (A : Φ.V → ValuationSubring Ω) (pl : Φ.V → HeightOneSpectrum (𝓞 F)) (e : Φ.Inf ≃ InfinitePlace F) (c : Φ.Inf → G F Ω), FLink l Φ S K π ι A pl e c → Φ.EC := by sorry
