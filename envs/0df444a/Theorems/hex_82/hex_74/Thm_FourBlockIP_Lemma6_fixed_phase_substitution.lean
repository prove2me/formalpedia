-- Prove2me | Theorems.hex_82.hex_74.Thm_FourBlockIP_Lemma6_fixed_phase_substitution
-- name    : FourBlockIP.Lemma6.fixed_phase_substitution
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:32:17.575909+00:00
-- url     : https://prove2.me/theorems/8274456d-b1a5-523a-91fc-10d4a1680936
-- title:
--   Lemma 18 of [Lig26]: the fixed-phase substitution $y=\hat r+Mv$
-- statement:
--   Let $C\in\mathbb Z^{m\times p}$, $A\in\mathbb Z^{m\times n}$, $V\in\mathbb R^{\ell\times p}$, $b\in\mathbb Z^m$, $w\in\mathbb R^\ell$ and $M\in\mathbb Z$, and substitute $y=\hat r+Mv$ with $\hat r,v\in\mathbb Z^p$. Then for all $x\in\mathbb Z^n$ and $s\in\mathbb Z^m$:
--
--   1. the coupling constraint becomes a constraint on the right-hand side only: $$C(\hat r+Mv)+Ax+s=b\iff Ax+s=(b-C\hat r)+M\,(-Cv);$$
--   2. the polyhedral constraint becomes a constraint on $v$: $$V(\hat r+Mv)\le w\iff M\,Vv\le w-V\hat r .$$
--
--   This is the substitution turning problem (15) into the fixed-phase problem (16) in the proof of Lemma 18 of [Lig26]. By item 1, the variables $(x,s)$ see $v$ only through the right-hand side $(b-C\hat r)+M(-Cv)$, i.e. through the value function $h(-Cv)$ on the dilated lattice. This is exactly where periodic convex extensibility of $h$ is used.
--
--   **Formalization Note** In the source $C$ occupies only the top rows; the statement is given for a general $C$ (pad with zero rows to recover the source).
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, p. 21, proof of Lemma 18 (= Lemma 6 of Koutecký–Lassota–Ligthart): 'Substitution in (15) yields the equivalent fixed phase problem min{g(r̂ + Mv) + f(x) + δ(s) | [C(r̂ + Mv); 0] + Ax + s = b, V(r̂ + Mv) ≤ w, ...} = min{g(r̂ + Mv) + f(x) + δ(s) | Ax + s = b + [−Cr̂ − CMv; 0], ..., MVv ≤ w − Vr̂, v ∈ Z^p}'.

import Mathlib

namespace FourBlockIP.Lemma6

theorem fixed_phase_substitution {m n p ℓ : ℕ} (C : Matrix (Fin m) (Fin p) ℤ) (A : Matrix (Fin m) (Fin n) ℤ)
    (V : Matrix (Fin ℓ) (Fin p) ℝ) (b : Fin m → ℤ) (w : Fin ℓ → ℝ) (M : ℤ)
    (rhat v : Fin p → ℤ) (x : Fin n → ℤ) (s : Fin m → ℤ) :
    (C.mulVec (rhat + M • v) + A.mulVec x + s = b ↔
        A.mulVec x + s = (b - C.mulVec rhat) + M • (-(C.mulVec v))) ∧
    ((∀ i, ∑ j, V i j * (((rhat + M • v) j : ℤ) : ℝ) ≤ w i) ↔
        (∀ i, (M : ℝ) * ∑ j, V i j * ((v j : ℤ) : ℝ) ≤ w i - ∑ j, V i j * ((rhat j : ℤ) : ℝ))) := by sorry

end FourBlockIP.Lemma6
