-- Prove2me | Theorems.hex_5f.hex_ee.Thm_GlobalTheory_GeoActCompare_coord_adelic
-- name    : GlobalTheory.GeoActCompare.coord_adelic
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:49:04.900776+00:00
-- url     : https://prove2.me/theorems/5feee244-69e0-5f5a-90cc-0e5c720a9961
-- title:
--   Geo Act Compare: coord adelic
-- statement:
--   The Geo Act Compare construction uses the coord adelic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralAdelicCoordinatesLatticeMod.lean#L287-L328
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralAdelicCoordinatesLatticeMod.lean#L287-L328

import Mathlib
import Definitions.hex_28.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorResIEqResS
import Definitions.hex_b3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicElementLatticeFullAndCompletion
import Definitions.hex_90.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicCompletionRationalPointsAndApproximation
import Definitions.hex_b8.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralAdelicCoordinatesLatticeMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GeoActCompare
open scoped TensorProduct Matrix nonZeroDivisors
open NumberField IsDedekindDomain

theorem GlobalTheory.GeoActCompare.coord_adelic (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
    (β : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) (L : Set (Fin n → GlobalTheory.AdLat.RA F E))
    (hL : ∀ z, z ∈ L ↔ ∀ i, (β⁻¹ : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)).1.mulVec
      (fun a => (Algebra.TensorProduct.comm F (FiniteAdeleRing (𝓞 F) F) E).toAlgHom.toRingHom (z a)) i ∈
        Formalism.L2.Herm.intAf F E)
    (M : ℕ) (hM : 0 < M) (A : FractionalIdeal (𝓞 E)⁰ E) (hA : A ≠ 0) (N : AddSubgroup (Fin n → GlobalTheory.AdLat.RA F E))
    (hN : N = AddSubgroup.closure {w | ∃ a : E, a ∈ A ∧ ∃ z ∈ L,
      w = fun i => ((1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] a) * z i})
    (Λ : Submodule (𝓞 E) (Fin n → E)) (hfg : Λ.FG) (hsp : Submodule.span E (Λ : Set (Fin n → E)) = ⊤)
    (hhat : N = GlobalTheory.AdLat.hat F (Λ : Set (Fin n → E)))
    {La : Type} [AddCommGroup La] [Module (𝓞 E) La] (ι : La →ₗ[𝓞 E] (Fin n → E)) (hinj : Function.Injective ι)
    (hran : LinearMap.range ι = Λ) :
    ∃ ρ : La →+ (Fin n → Formalism.L2.Herm.intAf F E),
      (∀ (b : 𝓞 E) (a : La), ρ (b • a) = Formalism.L2.DIV.oToS F E b • ρ a) ∧
      (∀ s : Fin n → Formalism.L2.Herm.intAf F E, ∃ (a : La) (s' : Fin n → Formalism.L2.Herm.intAf F E), s = ρ a + M • s') ∧
      (∀ I J : Ideal (𝓞 E), I * J = Ideal.span {(M : 𝓞 E)} → ∀ a : La, (∀ i, ρ a i ∈ Formalism.L2.DIV.idS F I) →
        a ∈ I • (⊤ : Submodule (𝓞 E) La)) ∧
      ∀ (κ : Matrix (Fin n) (Fin n) (GlobalTheory.AdLat.RA F E)) (y : GL (Fin n) (Formalism.L2.Herm.intAf F E)),
        κ.map (Algebra.TensorProduct.comm F (FiniteAdeleRing (𝓞 F) F) E).toAlgHom.toRingHom =
          (Formalism.L2.DIV.frGL β y).1 → ∀ a a' : La,
        (∃ w ∈ N, κ *ᵥ GlobalTheory.AdLat.fv F (ι a) - GlobalTheory.AdLat.fv F (ι a') = M • w) ↔
          ∃ s : Fin n → Formalism.L2.Herm.intAf F E, y.1 *ᵥ ρ a - ρ a' = M • s := by sorry
