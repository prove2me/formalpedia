-- Prove2me | Theorems.hex_8e.hex_79.Thm_RecoveryStorage3SUM_Tradeoff_collision_formula_general
-- name    : RecoveryStorage3SUM.Tradeoff.collision_formula_general
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:39:27.257131+00:00
-- url     : https://prove2.me/theorems/8e79fe1a-c1d7-5f6b-ada5-6264ac95c9d8
-- title:
--   Collision probability of $f:\alpha\to\beta$: $q(f)=\sum_r(|f^{-1}(r)|/|\alpha|)^2$
-- statement:
--   Collision probability of an arbitrary finite map, a generalization of the first display in the proof of Claim 4.2, Section 4.1, p.10.
--
--   Let $\alpha,\beta$ be finite sets and $f:\alpha\to\beta$ any map. Then
--
--   $$\frac{\bigl|\{(x,x')\in\alpha\times\alpha:\ f(x)=f(x')\}\bigr|}{|\alpha|^2}=\sum_{r\in\beta}\Bigl(\frac{|f^{-1}(r)|}{|\alpha|}\Bigr)^2 .$$
--
--   For independent uniform $x,x'\in\alpha$, the left side is the collision probability $q(f)=\Pr[f(x)=f(x')]$, and $|f^{-1}(r)|/|\alpha|=\Pr[f(x)=r]$. Claim 4.2 uses the special case of a self-map $f=G^{(k)}_i$ of $[2p]$. The general form applies to any finite map and is reusable wherever a collision probability is computed from preimage sizes.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, proof of Claim 4.2 ('q(f) = sum_r Pr[f(x)=r] Pr[f(x')=r] = sum_r (|f^{-1}(r)|/2p)^2'), p.10 (generalized to arbitrary finite maps); q(f) as in Lemma 2.3, p.6

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Generalization of the first display of Claim 4.2, p.10, to any map `f : α → β` between
finite types: the fraction of pairs `(x, x')` with `f x = f x'` (the collision probability of
`f` under independent uniform `x, x'`) equals `∑_r (|f⁻¹(r)| / |α|)^2`. -/
theorem collision_formula_general {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) :
    ((Finset.univ.filter (fun x : α × α => f x.1 = f x.2)).card : ℝ) /
        (Fintype.card α : ℝ) ^ 2 =
      ∑ r : β, (((Finset.univ.filter (fun x => f x = r)).card : ℝ) / Fintype.card α) ^ 2 := by sorry

end RecoveryStorage3SUM.Tradeoff
