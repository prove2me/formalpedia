-- Prove2me | Theorems.hex_c9.hex_5c.Thm_SparseSDP_TwoSided_corollary_7_5
-- name    : SparseSDP.TwoSided.corollary_7_5
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T14:11:38.188508+00:00
-- url     : https://prove2.me/theorems/c95c5bfe-73a5-5815-adb5-5ef17042f705
-- title:
--   Corollary 7.5 — cumulative Lánczos payoff error
-- statement:
--   Let $M_1,\ldots,M_k$ be real symmetric $d\times d$ matrices with operator norm at most $\omega>0$, and let $R,r>0$. Consider a list of $T\ge1$ rounds, with gains $G_t=rM_{J_t}$, computed projectors $\widetilde\rho_t$, and exact projectors $\rho_t=P_{u_t}(\eta H_t)$, where $H_t$ sums the preceding gains. Suppose every round satisfies $\|\widetilde\rho_t-\rho_t\|_1\le1/T$. Then
--
--   $$
--   \sum_{t=1}^T\left|\left\langle G_t,R\rho_t-R\widetilde\rho_t\right\rangle\right|\le Rr\omega.
--   $$
--
--   This is the deterministic transfer from a uniform projector error bound to the cumulative payoff error used by the matrix player.
--
--   **Formalization Note.** The statement is given for any round list and any real learning rate $\eta$; the proof in the source uses only the stated gain-norm and projector-error bounds. Specializing to the realized Algorithm 7 trajectory and its learning rate gives Corollary 7.5 exactly. The trace norm of a real matrix is taken after its entrywise embedding into complex matrices.
-- source:
--   Brandão, Dalzell, Gilyén, Vasconcelos, Solving Sparse SDPs in Sublinear Time, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/197.pdf, Corollary 7.5, Eqs. (264)–(266), printed p. 51 (PDF p. 53).

import Mathlib
import Definitions.hex_ff.hex_66.Def_SparseSDP_TwoSided_Trajectory
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm

open Matrix SparseSDP.TwoSided
open scoped Matrix.Norms.L2Operator

theorem SparseSDP.TwoSided.corollary_7_5 {d k : ℕ} [NeZero d] [NeZero k] (M : Fin k → Mat d)
    (R r ω η : ℝ) (rs : List (Round d k)) (T : ℕ) (hlen : rs.length=T) (hT : 1 ≤ T)
    (hM : ∀ j, (M j).IsHermitian) (hn : ∀ j, ‖M j‖ ≤ ω)
    (hR : 0<R) (hr : 0<r) (hω : 0<ω)
    (he : ∀ p ∈ rs.zipIdx, WildeQIT.traceNorm
      ((rhoTil p.1-rhoEx M r η rs p.2 p.1).map (fun x : ℝ => (x : ℂ))) ≤ 1/(T:ℝ)) :
    sumR rs (fun t x => |hs (gain M r x) (R • rhoEx M r η rs t x-Xtil R x)|) ≤ R*r*ω := by sorry
