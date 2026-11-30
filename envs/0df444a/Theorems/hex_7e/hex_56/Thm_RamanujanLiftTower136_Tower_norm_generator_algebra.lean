-- Prove2me | Theorems.hex_7e.hex_56.Thm_RamanujanLiftTower136_Tower_norm_generator_algebra
-- name    : RamanujanLiftTower136.Tower.norm_generator_algebra
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:58:12.556589+00:00
-- url     : https://prove2.me/theorems/7e560a5d-0985-523a-98ed-da612a957554
-- title:
--   Lemma 4.1 algebra: $\bar x=\mathrm{trd}(x)-x$, $x\bar x=\mathrm{nrd}(x)$, sign/scalar invariance of $f_j$, $u^2=1\Rightarrow u=\pm1$
-- statement:
--   This collects the algebraic identities used in the proof of Lemma 4.1 and in the construction (4.2)–(4.4) of the neighbor rules.
--
--   1. **Conjugation via the trace.** For every quaternion $x\in D$, $\bar x=\operatorname{trd}(x)-x$. Hence conjugation preserves every order containing $1$ and $x$ (the reduced trace being integral), in particular $E_0$.
--
--   2. **Conjugate as scaled inverse.** $x\bar x=\operatorname{nrd}(x)$. So if $\operatorname{nrd}(x)=\pi$, then $\bar x=\pi x^{-1}$, and conjugation induces projective inversion on $S_p$.
--
--   3. **Scalars do not change the fractional-linear action.** For a $2\times2$ matrix $g$ over $\mathbb Q_2$ and $c\ne0$, the map
--   $$\varphi_g(t)=\frac{g_{11}t+g_{12}/2}{2g_{21}t+g_{22}}$$
--   satisfies $\varphi_{cg}=\varphi_g$.
--
--   4. **Sign classes suffice.** Replacing $x_j$ by $-x_j$ does not change the neighbor rule: $\varphi_{\psi(\overline{-x})}=\varphi_{\psi(\bar x)}$.
--
--   5. **Normalized generators are unique up to sign.** If $u\in F$ satisfies $u^2=1$, then $u=\pm1$.
--
--   **Formalization Note** `conjugate`, `trd`, `nrd`, `scalar`, `psi` and `phi` are the platform definitions; `phi` returns the $2$-adic integer obtained from the fraction above.
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Section 4: proof of Lemma 4.1 ('Their equal reduced norms imply u^2 = 1, so they differ only by sign', 'Conjugation preserves E0, since x̄ = trd(x) − x', 'As x̄ = π x^{-1}, it induces projective inversion on S_p'), and after (4.2) ('Replacing x_j by −x_j changes neither the fractional-linear map nor the neighbor', 'scalars do not change a fractional-linear action')

import Definitions.hex_64.hex_61.Def_RamanujanLiftTower136_Tower_Construction

namespace RamanujanLiftTower136.Tower
theorem norm_generator_algebra :
    (∀ x : D, conjugate x = scalar (trd x) - x) ∧
    (∀ x : D, x * conjugate x = scalar (nrd x)) ∧
    (∀ (g : Matrix (Fin 2) (Fin 2) ℚ_[2]) (c : ℚ_[2]), c ≠ 0 → ∀ t : ℤ_[2], phi (c • g) t = phi g t) ∧
    (∀ (x : D) (t : ℤ_[2]), phi (psi (conjugate (-x))) t = phi (psi (conjugate x)) t) ∧
    (∀ u : F, u ^ 2 = 1 → u = 1 ∨ u = -1) := by sorry
end RamanujanLiftTower136.Tower
