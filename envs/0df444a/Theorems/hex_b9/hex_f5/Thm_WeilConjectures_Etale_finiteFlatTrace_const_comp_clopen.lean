-- Prove2me | Theorems.hex_b9.hex_f5.Thm_WeilConjectures_Etale_finiteFlatTrace_const_comp_clopen
-- name    : WeilConjectures.Etale.finiteFlatTrace_const_comp_clopen
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T04:42:38.04573+00:00
-- url     : https://prove2.me/theorems/b9f5be93-a5c2-5ce5-8d87-7f4ad4b612e4
-- title:
--   Transitivity of finite flat traces on constant sheaves
-- statement:
--   Let $X'\xrightarrow{ri}X\xrightarrow{qk}T$ and $pj=qkri$ with $ri$, $qk$, $pj$ finite, flat and of finite presentation, and $\nu\in\mathbb N$. On $\Lambda_{X',\nu}$, the transport along $pj=(qk)(ri)$, followed by the inverse of $(qk\,ri)_*\cong(qk)_*(ri)_*$, by $(qk)_*$ of the finite flat trace of $ri$ (read through `constIso`), and by the finite flat trace of $qk$ (read through `constIso`), equals the finite flat trace of $pj$ (read through `constIso`).
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 6.2.3 (Var 3), pp. 263–264. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_e4.hex_d4.Def_WeilConjectures_Etale_TraceFlatClopenRankHeavy
import Definitions.hex_01.hex_32.Def_WeilConjectures_Etale_TraceFlatDegreeZeroHeavy2
import Definitions.hex_9d.hex_e8.Def_WeilConjectures_Etale_TraceFlatLocalSectionsHeavy
import Definitions.hex_48.hex_e8.Def_WeilConjectures_Etale_TraceFlatSiteRankHeavy
import Mathlib
import Definitions.hex_45.hex_9d.Def_WeilConjectures_PoincareDuality_CurveTraceAux

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat WeilConjectures.PoincareDuality
local notation "PF" => smallEtalePushforward
local notation "PC" => smallEtalePushforwardComp
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.finiteFlatTrace_const_comp_clopen (ℓ : ℕ) [Fact ℓ.Prime] {X' X T P Q M : Scheme.{0}}
    (j : X' ⟶ P) (p : P ⟶ T) (k : X ⟶ Q) (q : Q ⟶ T) (i : X' ⟶ M) (r : M ⟶ X)
    [IsFinite (j ≫ p)] [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
    [IsFinite (k ≫ q)] [Flat (k ≫ q)] [LocallyOfFinitePresentation (k ≫ q)]
    [IsFinite (i ≫ r)] [Flat (i ≫ r)] [LocallyOfFinitePresentation (i ≫ r)]
    (h : j ≫ p = ((i ≫ r) ≫ k) ≫ q) (ν : ℕ) :
    eqToHom (congrArg (fun f => (PF f).obj ((CurveTr.Dsh ℓ X').obj ν)) (h.trans (Category.assoc (i ≫ r) k q))) ≫
      (PC (i ≫ r) (k ≫ q)).inv.app ((CurveTr.Dsh ℓ X').obj ν) ≫
      (PF (k ≫ q)).map ((PF (i ≫ r)).map (constIso (i ≫ r) ((CurveTr.Lseq ℓ).obj ν)).inv ≫
        (finiteFlatTrace (i ≫ r)).hom.app (const X ((CurveTr.Lseq ℓ).obj ν))) ≫
      (PF (k ≫ q)).map (constIso (k ≫ q) ((CurveTr.Lseq ℓ).obj ν)).inv ≫ (finiteFlatTrace (k ≫ q)).hom.app (const T ((CurveTr.Lseq ℓ).obj ν)) =
    (PF (j ≫ p)).map (constIso (j ≫ p) ((CurveTr.Lseq ℓ).obj ν)).inv ≫ (finiteFlatTrace (j ≫ p)).hom.app (const T ((CurveTr.Lseq ℓ).obj ν)) := by sorry
