-- Prove2me | Theorems.hex_95.hex_f7.Thm_WeilConjectures_Homological_isIso_homology_truncGEpi
-- name    : WeilConjectures.Homological.isIso_homology_truncGEpi
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T03:25:28.217706+00:00
-- url     : https://prove2.me/theorems/95f7f1bf-c5cc-5792-89ed-82b888346df8
-- title:
--   The truncation $K\to\tau_{\ge e}K$ is an isomorphism on $H^e$
-- statement:
--   For $K\in D^+(\mathcal A)$ and $e\in\mathbb Z$, $H^e$ of the truncation map $K\to\tau_{\ge e}K$ is an isomorphism.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Remark 13.12.4 (tag 08J5), p. 42 (canonical truncation triangle). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]

theorem WeilConjectures.Homological.isIso_homology_truncGEpi (K : DerivedCategory.Plus A) (e : ℤ) :
    IsIso ((DerivedCategory.Plus.homologyFunctor A e).map
      ((DerivedCategory.Plus.TStructure.t.truncGEπ e).app K)) := by sorry
