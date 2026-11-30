-- Prove2me | Theorems.hex_c0.hex_df.Thm_ParityBarrier563_Trilinear_restrExpect_avg_restrict
-- name    : ParityBarrier563.Trilinear.restrExpect_avg_restrict
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:58:46.155545+00:00
-- url     : https://prove2.me/theorems/c0df6ac2-0031-598a-ba7b-bf85daa985d2
-- title:
--   Averages are preserved by random restrictions (identity (2) with $H\equiv1$)
-- statement:
--   Let $V$ be a finite set of variables, let $p\in\mathbb R$, and let $\psi:\{0,1\}^V\to\mathbb R$. Write $\mathbb E_\rho$ for the (signed, when $p\notin[0,1]$) average over restrictions $\rho\in\{0,1,*\}^V$ with product weights $\prod_v w(\rho_v)$, where $w(*)=p$ and $w(0)=w(1)=(1-p)/2$. Then
--
--   $$\mathbb E_\rho\,\mathbb E_{z\in\{0,1\}^{\mathrm{live}(\rho)}}\bigl[\psi_\rho(z)\bigr]=\mathbb E_{x\in\{0,1\}^V}[\psi(x)].$$
--
--   For $0<p\le1$ this is the statement that filling the live coordinates of a $p$-random restriction with uniform bits produces a uniform point of the cube; applied to $\psi H$ it is identity (2) of §2.
--
--   **Formalization Note** The identity is a polynomial identity in $p$, so no range condition on $p$ is needed.
-- source:
--   Chukhin, Li, Mihajlin, Zhong, Breaking the Parity Barrier for Constant-Depth Circuits, STOC 2027 submission #563, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/563.pdf, §2, p.10, identity (2)

import Mathlib
import Definitions.hex_e7.hex_21.Def_ParityBarrier563_Trilinear_Restriction

set_option autoImplicit false

namespace ParityBarrier563.Trilinear

theorem restrExpect_avg_restrict (V : Type) [Fintype V] [DecidableEq V] (p : ℝ) (ψ : RealFn V) :
    restrExpect p (fun ρ : Restriction V => avg (restrict ρ ψ)) = avg ψ := by sorry

end ParityBarrier563.Trilinear
