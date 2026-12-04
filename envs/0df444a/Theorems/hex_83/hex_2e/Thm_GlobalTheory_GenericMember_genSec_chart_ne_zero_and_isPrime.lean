-- Prove2me | Theorems.hex_83.hex_2e.Thm_GlobalTheory_GenericMember_genSec_chart_ne_zero_and_isPrime
-- name    : GlobalTheory.GenericMember.genSec_chart_ne_zero_and_isPrime
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T19:18:41.355712+00:00
-- url     : https://prove2.me/theorems/832e4395-aa51-5152-a600-334aed9b5472
-- title:
--   Generic Member: gen Sec chart ne zero and is Prime
-- statement:
--   The Generic Member construction uses the gen Sec chart ne zero and is Prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericMemberSectionNeZeroIsPrimeAffineChart.lean#L13-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericMemberSectionNeZeroIsPrimeAffineChart.lean#L13-L78

import Mathlib
import Definitions.hex_72.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenVar
import Definitions.hex_92.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericLinearFormPrime
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_c8.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericMemberSectionNeZeroIsPrimeAffineChart
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CechPic GlobalTheory.GenericMember
open GlobalTheory.ThickeningDetermines (secIdeal)
open scoped TensorProduct
open GlobalTheory GlobalTheory.GenericMember

theorem GlobalTheory.GenericMember.genSec_chart_ne_zero_and_isPrime : ∀ (k : Type) [Field k] (N : ℕ) (X X' : Scheme.{0}) [IsIntegral X] (f : X ⟶ Sp k) (f' : X' ⟶ Sp (FractionRing (MvPolynomial (Fin N) k))) (π : X' ⟶ X) (L : LB X) (hL : L.IsLB) (b : Fin N → L.Sec) (V : X.Opens) (hne : (V : Set X).Nonempty) (hW : IsAffineOpen (π ⁻¹ᵁ V)) (c : L.ι) (hVc : V ≤ L.U c) (j : Fin N), IsUnit (resG X hVc ((b j).f c)) → letI : Algebra k Γ(X, V) := ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ f.appLE ⊤ V le_top).hom.toAlgebra; ∀ e : FractionRing (MvPolynomial (Fin N) k) ⊗[k] Γ(X, V) ≃+* Γ(X', π ⁻¹ᵁ V), (∀ a, e (1 ⊗ₜ a) = (π.app V).hom a) → (∀ q, e (q ⊗ₜ 1) = ((Scheme.ΓSpecIso _).inv ≫ f'.appLE ⊤ (π ⁻¹ᵁ V) le_top).hom q) → (genSec k N f' π L b).f (fun _ => c) ≠ 0 ∧ ((secIdeal (LB.isLB_pull hL π) (genSec k N f' π L b)).ideal ⟨π ⁻¹ᵁ V, hW⟩ = ⊤ ∨ ((secIdeal (LB.isLB_pull hL π) (genSec k N f' π L b)).ideal ⟨π ⁻¹ᵁ V, hW⟩).IsPrime ∧ ((secIdeal (LB.isLB_pull hL π) (genSec k N f' π L b)).ideal ⟨π ⁻¹ᵁ V, hW⟩).comap (π.app V).hom = ⊥) := by sorry
