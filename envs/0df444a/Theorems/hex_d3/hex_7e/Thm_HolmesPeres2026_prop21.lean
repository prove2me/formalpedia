-- Prove2me | Theorems.hex_d3.hex_7e.Thm_HolmesPeres2026_prop21
-- name    : HolmesPeres2026.prop21
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:32:35.657634+00:00
-- url     : https://prove2.me/theorems/d37e78d5-fe35-52bc-8c01-bdd1e3df4180
-- title:
--   Proposition 2.1(i): $q\,E_x[\tau_L(q)]=E[f_x(K)]$
-- statement:
--   Let $P$ be an irreducible transition matrix on a finite set $V$ with $|V|\ge2$. For $0<q\le1$ and $L\ge1$, $q\,E_x[\tau_L(q)]=E[f_x(K)]$, where $f_x(k)=E_x[\sigma(k)]$ is the expected time for the $P$-chain to visit every $v$ at least $k_v$ times and $K_v-1\sim\mathrm{Bin}(L_v-1,q)$ independently.
-- source:
--   M. Holmes, Y. Peres, Monotonicity of multiple-cover times under uniform speed-up, arXiv:2612.04666v1 (2026), Proposition 2.1(i), equation (2.3)

import Definitions.hex_79.hex_6c.Def_HolmesPeres2026_Defs
import Mathlib

namespace HolmesPeres2026

theorem prop21 {V : Type*} [Fintype V] [DecidableEq V] (P : V → V → ℝ) (hP : IsStochastic P) (hirr : IsIrreducible P)
    (hV : 2 ≤ Fintype.card V)
    (L : V → ℕ) (hL : ∀ v, 1 ≤ L v) (x : V) {q : ℝ} (hq : q ∈ Set.Ioc (0 : ℝ) 1) :
    q * expCover (lazy P q) x L =
      binomMix (fun k => expCover P x k) (fun v => L v - 1) q := by sorry

end HolmesPeres2026
