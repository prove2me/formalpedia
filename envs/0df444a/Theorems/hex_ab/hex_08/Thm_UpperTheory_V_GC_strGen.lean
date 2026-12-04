-- Prove2me | Theorems.hex_ab.hex_08.Thm_UpperTheory_V_GC_strGen
-- name    : UpperTheory.V.GC.strGen
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:19:19.414163+00:00
-- url     : https://prove2.me/theorems/ab0865ef-bc53-5400-8748-eaf53a5e98fe
-- title:
--   GC: str Gen
-- statement:
--   The GC construction uses the str Gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisCochains/StrGen.lean#L135-L279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisCochains/StrGen.lean#L135-L279

import Definitions.hex_ee.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_GLinkQuot
import Definitions.hex_24.hex_46.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_StrGen
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module UpperTheory.V UpperTheory.V.Fr UpperTheory.V.GC

theorem UpperTheory.V.GC.strGen :
    ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime] (k : Type) [Field k] [CharP k l] (U K₁ : Subgroup (G F Ω)) [K₁.Normal], K₁ ≤ U → IsOpen (K₁ : Set (G F Ω)) → ¬ l ∣ K₁.relIndex U → ∀ (Γ : Type) [Group Γ] [TopologicalSpace Γ] (π : U →* Γ), Continuous π → Function.Surjective π →
    ∀ (V : Type) [Fintype V] (Gv : V → Type) [∀ v, Group (Gv v)] [∀ v, TopologicalSpace (Gv v)] (loc : ∀ v, Gv v →* Γ) (κ : Γ →* kˣ), (∀ u : U, u.1 ∈ K₁ → κ (π u) = 1) →
    (∀ A : ValuationSubring Ω, ∀ u : U, u.1 ∈ Ine (F := F) A → u.1 ∈ K₁ → π u = 1 ∨ ∃ v s g, π u = g * loc v s * g⁻¹) →
    Module.rank k (H1C loc (chRep κ) fun _ => ⊥) ≤ Cardinal.lift.{0} (clRk l K₁) + (Nat.card {v // ∀ s, κ (loc v s) = 1} : Cardinal) := by sorry
