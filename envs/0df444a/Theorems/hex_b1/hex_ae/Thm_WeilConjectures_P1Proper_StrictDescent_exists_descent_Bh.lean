-- Prove2me | Theorems.hex_b1.hex_ae.Thm_WeilConjectures_P1Proper_StrictDescent_exists_descent_Bh
-- name    : WeilConjectures.P1Proper.StrictDescent.exists_descent_Bh
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:12:09.518659+00:00
-- url     : https://prove2.me/theorems/b1ae54ab-5891-5b84-8e0f-87b07ca2c78d
-- title:
--   Proper schemes over the strict henselization descend to a henselized neighbourhood
-- statement:
--   For a ring $A$ and a geometric point $\bar s:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ ($\Omega$ separably closed), $O^{sh}$ is the strict henselization at $\bar s$, with maximal ideal $\mathfrak m^{sh}$ and residue field $\kappa$. An affine étale neighbourhood of $\bar s$ (Lean `ANbhd s`) is an étale $A$-algebra $R$ with $\psi:R\to\Omega$ compatible with $\bar s$; $\mathfrak q=\ker\psi$, $B=R_{\mathfrak q}$, and $B^h$ is the henselization of $(B,\mathfrak m_B)$. For $A$ noetherian, every proper $X$ over $O^{sh}$ is the base change, along $B^h\to O^{sh}$ for some affine étale neighbourhood, of a proper scheme over $B^h$.
-- source:
--   Stacks Project, chapter Fundamental Groups of Schemes (chapter PDF compiled 2026-07-14), Lemma 9.1 (tag 0A48), proof, general case, p. 20. Stacks Project, chapter Limits of Schemes (chapter PDF compiled 2026-07-14), Lemma 13.3 (tag 0A0P), p. 34. Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 12.5 (tag 0A04), p. 36. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e1.hex_3a.Def_WeilConjectures_P1Proper_StrictDescentLevel

open WeilConjectures WeilConjectures.P1Proper
open WeilConjectures.P1Proper.StrictDescent
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry IsLocalRing
open WeilConjectures.Etale WeilConjectures.Etale.Henselization WeilConjectures.ArtinApprox
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
variable {A : Type} [CommRing A] {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ Spec (.of A))
variable {s}

theorem WeilConjectures.P1Proper.StrictDescent.exists_descent_Bh [IsNoetherianRing A] (X : Scheme.{0})
    (f : X ⟶ Spec (CommRingCat.of (OSh s))) [IsProper f] :
    ∃ (N : WeilConjectures.P1Proper.StrictDescent.ANbhd s) (X' : Scheme.{0}) (f' : X' ⟶ Spec (CommRingCat.of N.Bh)) (_ : IsProper f')
      (a : X ⟶ X'), IsPullback a f f' (Spec.map (CommRingCat.ofHom N.toOShh.toRingHom)) := by sorry
