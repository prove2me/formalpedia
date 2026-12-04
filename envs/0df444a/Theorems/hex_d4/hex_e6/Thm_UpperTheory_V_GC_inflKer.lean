-- Prove2me | Theorems.hex_d4.hex_e6.Thm_UpperTheory_V_GC_inflKer
-- name    : UpperTheory.V.GC.inflKer
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:42:52.383311+00:00
-- url     : https://prove2.me/theorems/d4e6c793-82a0-5a3f-894f-e18d48a57012
-- title:
--   GC: infl Ker
-- statement:
--   The GC construction uses the infl Ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisCochains/InflKer.lean#L146-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisCochains/InflKer.lean#L146-L206

import Definitions.hex_ee.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_GLinkQuot
import Definitions.hex_59.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_InflKer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module UpperTheory.V UpperTheory.V.Fr UpperTheory.V.GC

theorem UpperTheory.V.GC.inflKer :
    ∀ (l : ℕ) [Fact l.Prime] (Γ' : Type) [Group Γ'] [TopologicalSpace Γ'] [IsTopologicalGroup Γ'] [CompactSpace Γ'] [T2Space Γ'] [TotallyDisconnectedSpace Γ'] (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] [TotallyDisconnectedSpace Γ] (p : Γ' →* Γ) (hp : Continuous p), Function.Surjective p →
    ∀ (k : Type) [Field k] [Finite k] [CharP k l] (M : Type) [AddCommGroup M] [Module k M] [Module.Finite k M] [TopologicalSpace M] [DiscreteTopology M] (ρ : Representation k Γ M), ContAction ρ → ∀ (T : Type) [Fintype T] (Dq Jq : T → Subgroup Γ'), p.ker = (Subgroup.normalClosure (⋃ q, (Jq q : Set Γ'))).topologicalClosure →
    (∀ q, Module.Finite k (eqHom (ρ.comp p) (Dq q) (Jq q))) → Module.Finite k (H1 (ρ.comp p)) →
    Module.Finite k (H1 ρ) ∧ Module.Finite k (LinearMap.ker (resH2 ρ p hp)) ∧
    finrank k (LinearMap.ker (resH2 ρ p hp)) + finrank k (H1 (ρ.comp p)) ≤ finrank k (H1 ρ) + ∑ q, finrank k (eqHom (ρ.comp p) (Dq q) (Jq q)) := by sorry
