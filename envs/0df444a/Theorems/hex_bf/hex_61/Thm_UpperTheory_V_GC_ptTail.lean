-- Prove2me | Theorems.hex_bf.hex_61.Thm_UpperTheory_V_GC_ptTail
-- name    : UpperTheory.V.GC.ptTail
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:44:19.027705+00:00
-- url     : https://prove2.me/theorems/bf61db0d-41a7-5a42-849c-260cc6b3576f
-- title:
--   GC: pt Tail
-- statement:
--   The GC construction uses the pt Tail property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisCochains/PtTail.lean#L120-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisCochains/PtTail.lean#L120-L176

import Definitions.hex_ee.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_GLinkQuot
import Definitions.hex_64.hex_44.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_PtTail
import Theorems.hex_5d.hex_8c.Thm_ReciprocityTheory_Gal_continuous_locHom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module UpperTheory.V UpperTheory.V.Fr UpperTheory.V.GC
open UpperTheory.V.Loc GlobalTheory.Published GlobalTheory.Published.PoitouTate

theorem UpperTheory.V.GC.ptTail :
    LocalFiniteness → GlobalFiniteness → GlobalTheory.Published.PoitouTateNormalised → ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (S : Finset (HeightOneSpectrum (𝓞 F))), ContainsAbove S l → ∀ (A : S → ValuationSubring Ω), (∀ v, IsPlaceOver (A v) v.1) → ∀ (k : Type) [Field k] [Finite k] [CharP k l] (M : Type) [AddCommGroup M] [Module k M] [Module.Finite k M] [TopologicalSpace M] [DiscreteTopology M] (ρ : Representation k (GS Ω (S : Set (HeightOneSpectrum (𝓞 F)))) M), ContAction ρ →
    finrank k (Sha2 ρ (fun v => locHom (S : Set (HeightOneSpectrum (𝓞 F))) (A v)) fun v => continuous_locHom _ (A v)) + ∑ v, finrank k (H2 (ρ.comp (locHom (S : Set (HeightOneSpectrum (𝓞 F))) (A v)))) = finrank k (H2 ρ) + finrank k (Loc.H0dual (cycF F Ω l k) (ρ.comp (toGS Ω _))) := by sorry
