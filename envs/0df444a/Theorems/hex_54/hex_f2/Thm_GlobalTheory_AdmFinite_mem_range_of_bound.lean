-- Prove2me | Theorems.hex_54.hex_f2.Thm_GlobalTheory_AdmFinite_mem_range_of_bound
-- name    : GlobalTheory.AdmFinite.mem_range_of_bound
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:13:13.833257+00:00
-- url     : https://prove2.me/theorems/54f260da-3842-5e70-990b-9a91a88e3cba
-- title:
--   Adm Finite: mem range of bound
-- statement:
--   The Adm Finite construction uses the mem range of bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ToAmbCoefH1EqCoefAmbToAmb.lean#L85-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ToAmbCoefH1EqCoefAmbToAmb.lean#L85-L123

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_24.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodCoefficientRingPadicIntegersFinExt
import Definitions.hex_64.hex_a9.Def_BuildAid_D3
import Definitions.hex_aa.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ToAmbCoefH1EqCoefAmbToAmb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdmFinite
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
open scoped LaurentSeries PowerSeries
open ReciprocityTheory.Def (Z1 B1 H1)
variable {O : Type} [CommRing O]

theorem GlobalTheory.AdmFinite.mem_range_of_bound [IsDomain O] [IsDiscreteValuationRing O] {lam : O} (hl : Irreducible lam)
    {H : Type} [AddCommGroup H] [Module O H] [Module.Free O H] [Module.Finite O H] {F C : Submodule O H}
    (h : IsCompl F C) (A : ∀ (X : Type) [AddCommGroup X] [Module O X], Set (H ⊗[O] X))
    (hmap : ∀ (X X' : Type) [AddCommGroup X] [Module O X] [Finite X] [AddCommGroup X'] [Module O X'] [Finite X']
      (f : X →ₗ[O] X') (c : H ⊗[O] X), (c ∈ A X → f.lTensor H c ∈ A X') ∧
        (Function.Injective f → f.lTensor H c ∈ A X' → c ∈ A X))
    (hsub : ∀ (X : Type) [AddCommGroup X] [Module O X] [Finite X], ∀ c ∈ A X, ∀ c' ∈ A X, c - c' ∈ A X)
    (hF : ∀ (X : Type) [AddCommGroup X] [Module O X] [Finite X] (y : F ⊗[O] X), F.subtype.rTensor X y ∈ A X)
    (hk : Finite (O ⧸ Ideal.span {lam}) → ∀ (s : ℕ) (c : Fin s → H ⊗[O] (O ⧸ Ideal.span {lam})),
      (∀ a, c a ∈ A _) → IndepMod lam c → s ≤ Module.finrank O F)
    (X : Type) [AddCommGroup X] [Module O X] [Finite X] (c : H ⊗[O] X) (hc : c ∈ A X) :
    ∃ y : F ⊗[O] X, F.subtype.rTensor X y = c := by sorry
