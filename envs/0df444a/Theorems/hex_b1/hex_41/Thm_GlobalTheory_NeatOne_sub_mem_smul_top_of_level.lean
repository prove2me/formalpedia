-- Prove2me | Theorems.hex_b1.hex_41.Thm_GlobalTheory_NeatOne_sub_mem_smul_top_of_level
-- name    : GlobalTheory.NeatOne.sub_mem_smul_top_of_level
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:49:29.806477+00:00
-- url     : https://prove2.me/theorems/b1418615-894d-5c34-aac9-6f1fe16a537f
-- title:
--   Neat One: sub mem smul top of level
-- statement:
--   The Neat One construction uses the sub mem smul top of level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubMemSmulTopOfLevel.lean#L139-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubMemSmulTopOfLevel.lean#L139-L250

import Mathlib
import Definitions.hex_e9.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubMemSmulTopOfNeatLevel
import Definitions.hex_9f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeActionFramedPointsOfUnipotentModTwoPrimes
import Definitions.hex_86.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubMemSmulTopOfLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.DualWeyl GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.DefPt ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open scoped Matrix Classical
noncomputable section
open GlobalTheory GlobalTheory.NeatOne
variable {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M]

theorem GlobalTheory.NeatOne.sub_mem_smul_top_of_level (E : Type) [Field E] [NumberField E] (La Λ Q : Type) [AddCommGroup La] [Module (𝓞 E) La]
    [AddCommGroup Λ] [Module (𝓞 E) Λ] [AddCommGroup Q] [Module (𝓞 E) Q] (J : Ideal (𝓞 E)) (n N m g : ℕ) (I : Ideal (𝓞 E))
    (s : 𝓞 E) (ev : La →ₗ[𝓞 E] Q) (ψ : Λ →ₗ[𝓞 E] Q) (θ : Q →ₗ[𝓞 E] Q) (F : Λ →ₗ[𝓞 E] Λ) (gM : La →ₗ[𝓞 E] La)
    (hfin : Module.Finite (𝓞 E) Λ) (htf : Module.IsTorsionFree (𝓞 E) Λ) (hnJ : (n : 𝓞 E) ∈ J)
    (hev : ∀ a, ev a = 0 ↔ a ∈ J • (⊤ : Submodule (𝓞 E) La)) (hevs : ∀ q : Q, (∀ c ∈ J, c • q = 0) → ∃ a, ev a = q)
    (hψ : ∀ b, ψ b = 0 ↔ ∃ b', b = n • b') (hψs : ∀ q : Q, n • q = 0 → ∃ b, ψ b = q) (hFθ : ∀ b, ψ (F b) = θ (ψ b))
    (hθ : ∀ a, θ (ev (gM a)) = ev a) (hN : 0 < N) (hFN : F ^ N = 1) (hg : g.Prime) (hI : I ≠ ⊤) (hgI : (g : 𝓞 E) ∈ I)
    (hr : m + 1 < g) (hs1 : 1 - s ∈ I) (hs : ∀ a ∈ I, (g : 𝓞 E) ∣ s * a) (hJI : J ≤ I)
    (hu : ∀ x, ((gM - 1) ^ m) x ∈ I • (⊤ : Submodule (𝓞 E) La)) :
    ∀ a, gM a - a ∈ J • (⊤ : Submodule (𝓞 E) La) := by sorry
