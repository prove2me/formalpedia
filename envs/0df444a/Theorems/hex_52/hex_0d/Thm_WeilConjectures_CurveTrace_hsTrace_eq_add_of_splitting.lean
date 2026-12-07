-- Prove2me | Theorems.hex_52.hex_0d.Thm_WeilConjectures_CurveTrace_hsTrace_eq_add_of_splitting
-- name    : WeilConjectures.CurveTrace.hsTrace_eq_add_of_splitting
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:51:45.14609+00:00
-- url     : https://prove2.me/theorems/520d369f-5517-597a-8e7b-dedfc1dbdb49
-- title:
--   Additivity of the Hattori–Stallings trace on split short exact sequences
-- statement:
--   Let $0\to A\to B\to C\to0$ be a split exact sequence of finitely generated projective $R$-modules ($ri=\mathrm{id}$, $ps=\mathrm{id}$, $ir+sp=\mathrm{id}$) and $a,b,c$ compatible endomorphisms. Then $\operatorname{tr}(b)=\operatorname{tr}(a)+\operatorname{tr}(c)$ in $R/[R,R]$.
-- source:
--   Hattori (1965), Stallings (1965); standard; not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b4.hex_c8.Def_WeilConjectures_CurveTrace_PerfectCommutator
import Definitions.hex_46.hex_81.Def_WeilConjectures_CurveTrace_PerfectTrace

open WeilConjectures
open WeilConjectures.CurveTrace
open LinearMap
variable {R M N A B C : Type*} [Ring R]
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C]

theorem WeilConjectures.CurveTrace.hsTrace_eq_add_of_splitting [Module.Finite R A] [Module.Projective R A]
    [Module.Finite R B] [Module.Projective R B] [Module.Finite R C] [Module.Projective R C]
    (i : A →ₗ[R] B) (p : B →ₗ[R] C) (r : B →ₗ[R] A) (s : C →ₗ[R] B)
    (hri : r.comp i = LinearMap.id) (hps : p.comp s = LinearMap.id)
    (hid : i.comp r + s.comp p = LinearMap.id)
    {a : A →ₗ[R] A} {b : B →ₗ[R] B} {c : C →ₗ[R] C}
    (hi : b.comp i = i.comp a) (hp : p.comp b = c.comp p) :
    hsTrace b = hsTrace a + hsTrace c := by sorry
