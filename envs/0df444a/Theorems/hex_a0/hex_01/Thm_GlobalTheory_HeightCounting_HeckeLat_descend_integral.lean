-- Prove2me | Theorems.hex_a0.hex_01.Thm_GlobalTheory_HeightCounting_HeckeLat_descend_integral
-- name    : GlobalTheory.HeightCounting.HeckeLat.descend_integral
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:36:33.157355+00:00
-- url     : https://prove2.me/theorems/a001ab58-5f96-5bba-b240-54e6abc2bbd0
-- title:
--   Hecke Lat: descend integral
-- statement:
--   The Hecke Lat construction uses the descend integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeStableRationalLattice.lean#L363-L386
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeStableRationalLattice.lean#L363-L386

import Mathlib
import Definitions.hex_92.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentAndTwistData
import Definitions.hex_1c.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCentralGroupAlgebraIdempotentUniversal
import Definitions.hex_75.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedLatticeFinitelyGeneratedSpanning
import Definitions.hex_c9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodTwistSideFormsLeSpanGoodLiftForms
import Definitions.hex_e5.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeInIsotypicSup
import Definitions.hex_26.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeStableRationalLattice
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
attribute [local instance] GlobalTheory.HeightCounting.HeckeLat.algOKT
attribute [local instance] GlobalTheory.HeightCounting.HeckeLat.fracKT

theorem GlobalTheory.HeightCounting.HeckeLat.descend_integral (D : D7) (T : TwR D.LL0 D.nd) (S : RatDat D.ntw) (In : RatIn D S) (i : T.Tw) (j : ℕ) (b : Bool)
    (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) :
    ∃ Φ : S.WL j →+ FmT D T S i j b, (∀ (c : ↥D.LL0) (x : S.WL j), Φ ((c : D.what₂.LL) • x) = readT D T i b c • Φ x) ∧
      (∀ (f : Module.End D.what₂.LL (S.WL j)) (fr : Module.End S.Ks ↥(WKr D S j)),
        (∀ w : ↥(WKr D S j), (fr w : S.WL j) = f w) →
        ∀ x, Φ (f x) = LinearMap.baseChange (KT D T i b) fr (Φ x)) ∧
      (∀ w : ↥(WKr D S j), Φ (w : S.WL j) = (1 : KT D T i b) ⊗ₜ[S.Ks] w) ∧
      (∀ (a : 𝓞 D.what₂.LL) (w : ↥(WKr D S j)), ∃ o : T.O i, Φ ((a : D.what₂.LL) • (w : S.WL j)) = o • Φ w) ∧
      ∃ W0 : AddSubgroup (S.WL j), (∀ w : ↥(WKr D S j), (w : S.WL j) ∈ W0) ∧
        (∀ (c : ↥D.LL0), ∀ x ∈ W0, (c : D.what₂.LL) • x ∈ W0) ∧
        ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (v : ι → κ → S.WL j), (∀ t a, v t a ∈ W0) → ∀ o : ι → T.O i,
          (∀ a, ∑ t, o t • Φ (v t a) = 0) →
          o ∈ Submodule.span (T.O i) {x : ι → T.O i | ∃ c : ι → 𝓞 ↥D.LL0,
            (∀ a, ∑ t, ((c t : ↥D.LL0) : D.what₂.LL) • v t a = 0) ∧
            ∀ t, algebraMap (T.O i) (FractionRing (T.O i)) (x t) = readT D T i b (c t)} := by sorry
