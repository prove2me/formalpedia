-- Prove2me | Theorems.hex_a3.hex_2d.Thm_WeilConjectures_Etale_conjugateEquiv_ofNatIsoRight_left
-- name    : WeilConjectures.Etale.conjugateEquiv_ofNatIsoRight_left
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T15:14:19.603102+00:00
-- url     : https://prove2.me/theorems/a32db944-70d4-52aa-890b-1ed13fb4ebb1
-- title:
--   Conjugates after replacing a right adjoint by an isomorphic one
-- statement:
--   For adjunctions $L_1\dashv R_1$, $L_2\dashv R_2$, an isomorphism $e:R_1\cong R'_1$ and $\alpha:L_2\to L_1$, the conjugate of $\alpha$ for $L_1\dashv R'_1$ is $e^{-1}$ followed by the conjugate for $L_1\dashv R_1$.
-- source:
--   Stacks Project, chapter Categories (chapter PDF compiled 2026-07-14), Lemma 4.24.8 (tag 0B65), p. 38 (transformations of left adjoints and of right adjoints correspond). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry
variable {C D : Type*} [Category* C] [Category* D] {L₁ L₂ : C ⥤ D} {R₁ R₁' R₂ : D ⥤ C}

theorem WeilConjectures.Etale.conjugateEquiv_ofNatIsoRight_left (adj₁ : L₁ ⊣ R₁) (e : R₁ ≅ R₁') (adj₂ : L₂ ⊣ R₂)
    (α : L₂ ⟶ L₁) :
    conjugateEquiv (adj₁.ofNatIsoRight e) adj₂ α = e.inv ≫ conjugateEquiv adj₁ adj₂ α := by sorry
