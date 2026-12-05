-- Prove2me | Theorems.hex_65.hex_f2.Thm_WeilConjectures_TraceFormula_Finiteness_eq_of_qf_hf
-- name    : WeilConjectures.TraceFormula.Finiteness.eq_of_qf_hf
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T06:57:38.882161+00:00
-- url     : https://prove2.me/theorems/65f2941f-4c28-5f3a-a15f-73d7aa7176e4
-- title:
--   Maps to the descended cover are determined by two invariants
-- statement:
--   Two maps $\tau_1,\tau_2$ from an étale $Y$ to $\operatorname{Spec}(S\otimes_R$ `Cf`$)$ that agree after `qf` and take the same values under `hf` at every point are equal.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_13.hex_7b.Def_WeilConjectures_TraceFormula_FinitenessCoverAffine

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite TensorProduct
open WeilConjectures.Etale WeilConjectures.Etale.Torsor
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
universe u
variable {R : Type u} [CommRing R] {Z : Scheme.{u}} {θ : Z ≅ SpecR R}
variable {L : SmallEtaleAbelianSheaf Z} {M₀ : Type u} [AddCommGroup M₀] [Finite M₀]
  [Fintype (AddAut M₀)] [DecidableEq (AddAut M₀)]
  {S : Type u} [CommRing S] [Algebra R S] [Algebra.Etale R S] [Module.FaithfullyFlat R S]
  {x : M₀ →+ Γs L (obj θ S)}

theorem WeilConjectures.TraceFormula.Finiteness.eq_of_qf_hf (hx : IsFrame x) {Y : Z.Etale} (τ₁ τ₂ : Y ⟶ obj θ (S ⊗[R] Cf hx))
    (hq : τ₁ ≫ qf hx = τ₂ ≫ qf hx) (hh : ∀ y, hf hx (τ₁.left y) = hf hx (τ₂.left y)) :
    τ₁ = τ₂ := by sorry
