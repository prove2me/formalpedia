-- Prove2me | Theorems.hex_a9.hex_df.Thm_UpperTheory_V_GC_levelS
-- name    : UpperTheory.V.GC.levelS
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:19:41.29922+00:00
-- url     : https://prove2.me/theorems/a9dfee4a-fa0f-5837-b474-8a72761403e1
-- title:
--   GC: level S
-- statement:
--   The GC construction uses the level S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisCochains/LevelS.lean#L20-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisCochains/LevelS.lean#L20-L87

import Definitions.hex_ee.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_GLinkQuot
import Definitions.hex_17.hex_37.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_RamFinite
import Definitions.hex_12.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCyclotomicBlockCocyclesLeSha
import Definitions.hex_4a.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_LevelS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module UpperTheory.V UpperTheory.V.Fr UpperTheory.V.GC

theorem UpperTheory.V.GC.levelS :
    ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime] (S : Finset (HeightOneSpectrum (𝓞 F))) (K : Subgroup (G F Ω)) (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] [TotallyDisconnectedSpace Γ] (π : G F Ω →* Γ), GLink l S K π →
    ∃ (S' : Finset (HeightOneSpectrum (𝓞 F))) (p : GS Ω (S' : Set (HeightOneSpectrum (𝓞 F))) →* Γ), S ⊆ S' ∧ Continuous p ∧ Function.Surjective p ∧ p.comp (toGS Ω _) = π ∧ ∀ A : HeightOneSpectrum (𝓞 F) → ValuationSubring Ω, (∀ v, IsPlaceOver (A v) v) →
    p.ker = (Subgroup.normalClosure (⋃ q : {v // v ∈ S' ∧ v ∉ S}, (((Ine (F := F) (A q.1) ⊓ K).map (toGS Ω (S' : Set (HeightOneSpectrum (𝓞 F)))) : Subgroup _) : Set (GS Ω (S' : Set (HeightOneSpectrum (𝓞 F))))))).topologicalClosure := by sorry
