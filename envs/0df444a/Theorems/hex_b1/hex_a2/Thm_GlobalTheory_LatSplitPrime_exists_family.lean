-- Prove2me | Theorems.hex_b1.hex_a2.Thm_GlobalTheory_LatSplitPrime_exists_family
-- name    : GlobalTheory.LatSplitPrime.exists_family
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:52:06.550871+00:00
-- url     : https://prove2.me/theorems/b1a25b03-cf85-5a8a-956a-c969edc6788b
-- title:
--   Lat Split Prime: exists family
-- statement:
--   The Lat Split Prime construction uses the exists family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLatticeSplitIndexPrimeTo.lean#L342-L451
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLatticeSplitIndexPrimeTo.lean#L342-L451

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_bf.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HermitianFormsSameSignatureSameSpace
import Definitions.hex_4b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SignatureHermitianModelOfDatum
import Definitions.hex_fd.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeSplitIndexPrimeTo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.HermModel
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.LatSplitPrime
variable {E : Type} [Field E] [NumberField E]
variable [IsCMField E] {M : Type} [AddCommGroup M] [Module (𝓞 E) M] [Module.Finite (𝓞 E) M]
  {σ : 𝓞 E →+* 𝓞 E} {r : ℕ}

theorem GlobalTheory.LatSplitPrime.exists_family (h : M →ₗ[𝓞 E] M →ₛₗ[σ] 𝓞 E) (G : Matrix (Fin r) (Fin r) E)
    (φ : M →ₗ[𝓞 E] (Fin r → E)) (hinj : Function.Injective φ) (hspan : Submodule.span E (Set.range φ) = ⊤)
    (hh : ∀ x y, (h x y : E) = FD.herm G (φ x) (φ y)) (hσ : ∀ a, σ (σ a) = a) (hs : ∀ x y, σ (h x y) = h y x)
    {q : ℕ} (hq : q.Prime) (ρ : 𝓞 E) (hρ : σ ρ = -ρ) (hρq : IsCoprime (2 * ρ) (q : 𝓞 E))
    (hperf : ∀ x, (∀ y, (q : 𝓞 E) ∣ h x y) → ∃ z, x = (q : 𝓞 E) • z) {p : ℕ} (hp : p ≤ r)
    (hsig : ∀ τ : E →+* ℂ, ∃ Q : Matrix (Fin r) (Fin r) ℂ, Q.det ≠ 0 ∧
      FD.gram τ G Q = Matrix.diagonal fun a : Fin r => ((FD.sgn p (a : ℕ) : ℝ) : ℂ)) (k : ℕ) (hk : k ≤ p) :
    ∃ v : Fin k → M, (∀ i j, i ≠ j → h (v i) (v j) = 0) ∧ (∀ i (τ : E →+* ℂ), 0 < (τ (h (v i) (v i) : E)).re) ∧
      ∀ i, IsCoprime (h (v i) (v i)) (q : 𝓞 E) := by sorry
