-- Prove2me | Theorems.hex_9e.hex_0a.Thm_UpperTheory_V_Chr_selFam
-- name    : UpperTheory.V.Chr.selFam
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:28:45.550266+00:00
-- url     : https://prove2.me/theorems/9e0a285e-cb6f-4bd2-96ab-db1787ab08e6
-- title:
--   Chr: sel Fam
-- statement:
--   The Chr construction uses the sel Fam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CharacterLevelBounds/SelFam.lean#L51-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CharacterLevelBounds/SelFam.lean#L51-L65

import Definitions.hex_45.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ShaFamMono
import Definitions.hex_2a.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PartsSign
import Definitions.hex_29.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_SelFam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.V.Chr

theorem UpperTheory.V.Chr.selFam :
    ∀ (R G M : Type) [CommRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup M] [Module R M]
          [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousConstSMul R M] [DiscreteTopology M] (ρ : Representation R G M) (U : Subgroup G) (𝒟 𝒟' : Set (Subgroup G)) (ι : Type) [Fintype ι] (I D : ι → Subgroup G) (h : ∀ i, I i ≤ D i),
          (∀ i, I i ∈ 𝒟) → (∀ D' ∈ 𝒟', D' ∈ 𝒟 ∨ ∃ i, ∃ u ∈ U, ∀ x ∈ U ⊓ D', u⁻¹ * x * u ∈ D i) →
          Module.length R (LocSel ρ U 𝒟) ≤ Module.length R (LocSel ρ U 𝒟') +
            ∑ i, Module.length R (LinearMap.ker (resU ρ (inf_le_inf_left U (h i)))) := by sorry
