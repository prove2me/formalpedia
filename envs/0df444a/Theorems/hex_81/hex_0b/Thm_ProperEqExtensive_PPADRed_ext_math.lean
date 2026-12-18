-- Prove2me | Theorems.hex_81.hex_0b.Thm_ProperEqExtensive_PPADRed_ext_math
-- name    : ProperEqExtensive.PPADRed.ext_math
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:19:44.810851+00:00
-- url     : https://prove2.me/theorems/810bb2b9-21a0-5295-94da-360924cce215
-- title:
--   Extraction LP: vertices round to exact proper equilibria
-- statement:
--   **Mathematical part of the extraction step** of the PPAD membership proof for exact normal-form proper equilibria of polymatrix extensive-form games.
--
--   Let $\Gamma$ be a polymatrix extensive-form game with code length $s = |\langle\Gamma\rangle|$, and let $\hat\varepsilon = 2^{-(s+10)^6}$. Let $z\in\mathbb Q^N$ be a rational vector whose profile $x$ (coordinates $1,\dots,d$) is a floor $\hat\varepsilon$-sequentially proper equilibrium. Write $Q = Q_x(\hat\varepsilon)\subseteq\mathbb R^d$ for the extraction polyhedron frozen at the pattern of $x$ (definition `ProperEqExtensive_PPADRed_Ext`). Then:
--
--   1. $Q$ is nonempty;
--   2. $Q$ is bounded;
--   3. for every rational vertex $v$ of $Q$, the profile obtained by rounding every coordinate of $v$ to the closest continued-fraction convergent with denominator at most $2^{(s+10)^3}$ is an exact normal-form proper equilibrium of $\Gamma$.
--
--   This is the correctness half of the extraction map $P'$ in the reduction from exact proper equilibria of polymatrix games to PPAD. Every point of $Q(\varepsilon)$ is a floor $\varepsilon$-sequentially proper equilibrium, and every vertex of $Q(\hat\varepsilon)$ lies on a rational curve of vertices of $Q(\varepsilon)$, $0<\varepsilon\le\hat\varepsilon$. The curve converges to a rational point whose denominator is small enough to be recovered by rounding.
-- source:
--   arXiv:2602.10096v1, Theorem 5.7 (PPAD membership; extraction via LP (4), Lemma 5.4)

import Mathlib
import Definitions.hex_59.hex_3d.Def_ProperEqExtensive_PPADRed_Ext

namespace ProperEqExtensive.PPADRed

open ProperEqExtensive

theorem ext_math (Γ : EFG) (hp : Γ.IsPolymatrix) (N : ℕ) (z : Fin N → ℚ) (hz : Γ.IsEpsSeqProperEqFloor (ppadEps Γ) (Γ.unflat (Circuit.extend fun k => (z k : ℝ)))) : (Ext.extPoly Γ (Ext.zProf Γ z) (ppadEps Γ)).Nonempty ∧ (∃ B : ℝ, ∀ x ∈ Ext.extPoly Γ (Ext.zProf Γ z) (ppadEps Γ), ∀ c, |x c| ≤ B) ∧ ∀ l : List ℚ, (fun c : Fin Γ.dim => ((l.getD c 0 : ℚ) : ℝ)) ∈ Set.extremePoints ℝ (Ext.extPoly Γ (Ext.zProf Γ z) (ppadEps Γ)) → Γ.IsNFProperEqPoint (Γ.ofRat (Ext.extOut Γ l)) := by sorry

end ProperEqExtensive.PPADRed
