-- Prove2me | Theorems.hex_8c.hex_a2.Thm_UpperTheory_V_GC_H2_galois_quotient_eq
-- name    : UpperTheory.V.GC.H2_galois_quotient_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:18:11.685108+00:00
-- url     : https://prove2.me/theorems/8ca2c7e1-f246-5204-8208-a4be4a4e13dc
-- title:
--   GC: H2 galois quotient eq
-- statement:
--   The GC construction uses the H2 galois quotient eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisCochains/H2GaloisQuotientEq.lean#L87-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisCochains/H2GaloisQuotientEq.lean#L87-L165

import Definitions.hex_ee.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_GLinkQuot
import Definitions.hex_4a.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_LevelS
import Definitions.hex_59.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_InflKer
import Definitions.hex_2a.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_TameEq
import Definitions.hex_eb.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_IsClosedOfClosedFiniteIndex
import Definitions.hex_64.hex_44.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_PtTail
import Definitions.hex_02.hex_76.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_GlobEuler
import Definitions.hex_33.hex_17.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_DecZhat
import Definitions.hex_09.hex_f5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_QuotProf
import Definitions.hex_46.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_H2GaloisQuotientEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module UpperTheory.V UpperTheory.V.Fr UpperTheory.V.GC

theorem UpperTheory.V.GC.H2_galois_quotient_eq :
    Hypotheses₂ → ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime], IsTotallyReal F → ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (K : Subgroup (G F Ω)) (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] [TotallyDisconnectedSpace Γ] (π : G F Ω →* Γ) (h : GLink l S K π) (k : Type) [Field k] [Finite k] [CharP k l] (M : Type) [AddCommGroup M] [Module k M] [Module.Finite k M] [TopologicalSpace M] [DiscreteTopology M] (ρ : Representation k Γ M), ContAction ρ →
    ∀ c : InfinitePlace F → G F Ω, (∀ w, IsCCAt w (c w)) → ∀ (A : S → ValuationSubring Ω), (∀ v, IsPlaceOver (A v) v.1) → Module.Finite k (H1 ρ) ∧ Module.Finite k (H2 ρ) ∧
    finrank k (Sha2 ρ (fun v => π.comp (Dec (F := F) (A v)).subtype) fun v => h.cont.comp continuous_subtype_val) + ∑ v, finrank k (H2 (ρ.comp (π.comp (Dec (F := F) (A v)).subtype))) + finrank k (H0 ρ) + finrank ℚ F * finrank k M ≤
      finrank k (H1 ρ) + ∑ w, finrank k (LinearMap.ker (ρ (π (c w)) - 1)) + finrank k (Loc.H0dual (cycF F Ω l k) (ρ.comp π)) := by sorry
