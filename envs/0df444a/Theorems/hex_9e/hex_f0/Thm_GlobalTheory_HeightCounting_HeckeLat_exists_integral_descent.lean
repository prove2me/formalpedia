-- Prove2me | Theorems.hex_9e.hex_f0.Thm_GlobalTheory_HeightCounting_HeckeLat_exists_integral_descent
-- name    : GlobalTheory.HeightCounting.HeckeLat.exists_integral_descent
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:26:50.048603+00:00
-- url     : https://prove2.me/theorems/9ef06d16-22ef-5f29-849a-bf9c58bd6a4d
-- title:
--   Hecke Lat: exists integral descent
-- statement:
--   The Hecke Lat construction uses the exists integral descent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeStableRationalLattice.lean#L140-L281
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeStableRationalLattice.lean#L140-L281

import Mathlib
import Definitions.hex_92.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentAndTwistData
import Definitions.hex_1c.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCentralGroupAlgebraIdempotentUniversal
import Definitions.hex_75.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedLatticeFinitelyGeneratedSpanning
import Definitions.hex_c9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodTwistSideFormsLeSpanGoodLiftForms
import Definitions.hex_e5.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeInIsotypicSup
import Definitions.hex_26.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeStableRationalLattice
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.HeckeLat

theorem GlobalTheory.HeightCounting.HeckeLat.exists_integral_descent {LL : Type} [Field LL] [NumberField LL] (L0 : IntermediateField ℚ LL) {Ks : Type} [Field Ks]
    [Algebra Ks LL] (kKs : Ks →+* L0) (hk : ∀ x, ((kKs x : L0) : LL) = algebraMap Ks LL x)
    {WL : Type} [AddCommGroup WL] [Module LL WL] [Module Ks WL] [IsScalarTower Ks LL WL]
    (WK : Submodule Ks WL) {n : ℕ} (bs : Fin n → WL) (hb : ∀ i, bs i ∈ WK) (hKi : LinearIndependent Ks bs)
    (hKs : Submodule.span Ks (Set.range bs) = WK) (hLi : LinearIndependent LL bs)
    (hLs : Submodule.span LL (Set.range bs) = ⊤) {O K : Type}
    [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] [Field K] [Algebra O K] [IsFractionRing O K] [Algebra Ks K]
    (rd : L0 →+* K) (hrd : ∀ s, algebraMap Ks K s = rd (kKs s)) :
    ∃ Φ : WL →+ K ⊗[Ks] WK, (∀ (c : L0) (x : WL), Φ ((c : LL) • x) = rd c • Φ x) ∧
      (∀ (f : WL →ₗ[LL] WL) (fr : WK →ₗ[Ks] WK), (∀ w : WK, (fr w : WL) = f w) →
        ∀ x, Φ (f x) = LinearMap.baseChange K fr (Φ x)) ∧
      (∀ w : WK, Φ (w : WL) = (1 : K) ⊗ₜ[Ks] w) ∧
      (∀ (a : 𝓞 LL) (w : WK), ∃ o : O, Φ ((a : LL) • (w : WL)) = algebraMap O K o • ((1 : K) ⊗ₜ[Ks] w)) ∧
      (∀ c : 𝓞 L0, ∃ o : O, algebraMap O K o = rd c) ∧
      ∃ W0 : AddSubgroup WL, (∀ w : WK, (w : WL) ∈ W0) ∧ (∀ (c : L0), ∀ x ∈ W0, (c : LL) • x ∈ W0) ∧
        ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (v : ι → κ → WL), (∀ t a, v t a ∈ W0) → ∀ o : ι → O,
          (∀ a, ∑ t, algebraMap O K (o t) • Φ (v t a) = 0) →
          o ∈ Submodule.span O {x : ι → O | ∃ c : ι → 𝓞 L0, (∀ a, ∑ t, ((c t : L0) : LL) • v t a = 0) ∧
            ∀ t, algebraMap O K (x t) = rd (c t)} := by sorry
