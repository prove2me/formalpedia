-- Prove2me | Theorems.hex_71.hex_b4.Thm_WeilConjectures_TraceFormula_Univ_quasiIsoModel_of_lamModelU
-- name    : WeilConjectures.TraceFormula.Univ.quasiIsoModel_of_lamModelU
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-05T18:12:50.37075+00:00
-- url     : https://prove2.me/theorems/71b49523-a0bb-5497-8136-f5523cecd682
-- title:
--   A compatible system of flat level models yields a quasi-isomorphism model by matrix complexes
-- statement:
--   Let $\ell$ be a prime, $X$ a scheme with an endomorphism $g$, and suppose given, for every $\nu\ge0$, a bounded complex $L_\nu$ of flat $\mathbb Z/\ell^{\nu+1}$-modules (in an arbitrary universe) with $H^i(L_\nu)\cong H^i(X,\mathbb Z/\ell^{\nu+1})$, surjective reductions $L_{\nu+1}\to L_\nu$ with kernel $\ell^{\nu+1}L_{\nu+1}$, and compatible actions of $g$. If the groups $H^i(X,\mathbb Z/\ell)$ are finite and vanish for $i>N$, then there is a quasi-isomorphism model of the cohomology of $X$: bounded complexes of finite free $\mathbb Z/\ell^{\nu+1}$-modules given by matrices, compatible with reduction and with the action of $g$.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, « Rapport sur la formule des traces », 4.11: the complexes $K_n$ are realized by bounded complexes of finite free $\mathbb Z/\ell^{n+1}$-modules with the reduction maps $K_n\otimes\mathbb Z/\ell^n\to K_{n-1}$ isomorphisms (by SGA 5 XV 3.3), pp. 96-97 (PDF pp. 101-102). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_61.hex_f3.Def_WeilConjectures_Etale_PadicSystems
import Definitions.hex_e9.hex_9c.Def_WeilConjectures_TraceFormula_CorollaryLamModel
import Definitions.hex_50.hex_b2.Def_WeilConjectures_TraceFormula_CorollaryModelMat
import Definitions.hex_70.hex_a6.Def_WeilConjectures_TraceFormula_CorollaryUnivBase
import Definitions.hex_1c.hex_1d.Def_WeilConjectures_TraceFormula_CorollaryUnivMain
import Definitions.hex_3b.hex_cb.Def_WeilConjectures_TraceFormula_LevelExactSequence
import Definitions.hex_f2.hex_78.Def_WeilConjectures_TraceFormula_MatrixComplex
import Definitions.hex_a9.hex_61.Def_WeilConjectures_TraceFormula_MatrixComplexHomotopy
import Definitions.hex_db.hex_23.Def_WeilConjectures_TraceFormula_MinimalModelRectification
import Definitions.hex_6b.hex_42.Def_WeilConjectures_TraceFormula_ModuleComplexes
import Definitions.hex_96.hex_75.Def_WeilConjectures_TraceFormula_QuasiIsoModel

set_option autoImplicit false
open WeilConjectures.TraceFormula.Univ
open CategoryTheory AlgebraicGeometry Matrix
open WeilConjectures.Etale WeilConjectures.TraceFormula WeilConjectures.TraceFormula.Model WeilConjectures.TraceFormula.Minimal WeilConjectures.TraceFormula.Assembly
universe u w

open WeilConjectures.TraceFormula.Lam

theorem WeilConjectures.TraceFormula.Univ.quasiIsoModel_of_lamModelU (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{u}} {g : X ⟶ X} (Lm : LamModelU.{u, w} ℓ X g) (N : ℕ)
    (hfin : ∀ i, Finite (Hfin ℓ X 0 i)) (hvan : ∀ i, N < i → Subsingleton (Hfin ℓ X 0 i)) :
    Nonempty (QuasiIsoModel ℓ X g N) := by sorry
