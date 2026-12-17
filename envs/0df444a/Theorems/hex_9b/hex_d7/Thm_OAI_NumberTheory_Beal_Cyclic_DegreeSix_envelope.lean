-- Prove2me | Theorems.hex_9b.hex_d7.Thm_OAI_NumberTheory_Beal_Cyclic_DegreeSix_envelope
-- name    : OAI.NumberTheory.Beal.Cyclic.DegreeSix.envelope
-- status  : Proved
-- author  : @Tariolle
-- created : 2026-12-17T00:56:15.871314+00:00
-- url     : https://prove2.me/theorems/9bd71625-8b0b-538d-9603-9114e1329a96
-- title:
--   Inverse-stable two-element envelope of a quadratic ratio
-- statement:
--   Let $X,Y$ be integers with $X\ne0$, $Y\ne0$, $Y\ne X$, and let $x,y,\omega\in\overline{\mathbb Q}$ with $x^2=X$ and $y^2=Y$. Put $t=\frac{y+x}{y-x}$. Then there is a finite set $R\subset\overline{\mathbb Q}$ with
--
--   $$|R|=2,\qquad t\in R,$$
--
--   such that $R$ is inverse-stable for $\omega$ (every automorphism $\sigma$ of $\overline{\mathbb Q}$ maps $R$ into $R$ when $\sigma\omega=\omega$ and into $R^{-1}$ otherwise) and every element of $R$ is different from $0$, $1$ and $-1$.
--
--   This provides the finite set $R$ required by the global cyclic height inequality when it is applied to a sum of two squares roots $X=x^2$, $Y=y^2$; the set is $\{t,t^{-1}\}$.
-- source:
--   F. Tariolle, A Lean Proof of the Brocard–Ramanujan Conjecture, https://arxiv.org/abs/2612.26449, Section 2 (proof of Lemma 3). Lean: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Cyclic/DegreeSixBound.lean#L261-L298

import Definitions.hex_a2.hex_5e.Def_OAI_NumberTheory_Beal_Cyclic_Cover
import Definitions.hex_f2.hex_8a.Def_OAI_NumberTheory_Beal_Jets
import Definitions.hex_6a.hex_b5.Def_OAI_NumberTheory_Beal_Cyclic_Global
import Definitions.hex_8f.hex_3f.Def_OAI_NumberTheory_Beal_Cyclic_Local
import Definitions.hex_5e.hex_76.Def_OAI_NumberTheory_Beal_PrimitiveSum
import Definitions.hex_0a.hex_d1.Def_OAI_NumberTheory_Beal_Numerics_Raw
import Definitions.hex_6c.hex_8a.Def_OAI_NumberTheory_Beal_Numerics_Interval
import Definitions.hex_e4.hex_2b.Def_OAI_NumberTheory_Beal_Numerics_Exp
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open OAI OAI.NumberTheory OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape Real
variable {A J C a b : ℕ} {i j : ℝ} {p : Nat.Primes}
variable {s : Bool} {m M : ℝ}
variable {x y : PadicAlgCl p.val} {X Y : ℤ}

theorem OAI.NumberTheory.Beal.Cyclic.DegreeSix.envelope {x y : Qbar} (ω : Qbar) (hx : x^2 = X) (hy : y^2 = Y)
    (hX : X ≠ 0) (hY : Y ≠ 0) (hd : Y ≠ X) :
    ∃ R : Finset Qbar, R.card = 2 ∧ (y+x)/(y-x) ∈ R ∧ inverseStable ω R ∧
      (∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) := by sorry
