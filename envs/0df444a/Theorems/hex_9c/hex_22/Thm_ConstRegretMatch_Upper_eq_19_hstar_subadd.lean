-- Prove2me | Theorems.hex_9c.hex_22.Thm_ConstRegretMatch_Upper_eq_19_hstar_subadd
-- name    : ConstRegretMatch.Upper.eq_19_hstar_subadd
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T20:42:55.695168+00:00
-- url     : https://prove2.me/theorems/9c22f276-6df3-5ab7-a29f-f5cb8f9c7463
-- title:
--   (19), p. 39 — subadditivity of $h^*$: $h^*(u+v)\le h^*(u)+h^*(v)$
-- statement:
--   Let $M$ be the matching matrix of a matching network with $n$ agent types and $d$ matches, let $\mathcal M_0$ be a set of removed (redundant) matches and $\mathcal Q_0$ a set of agent types, and let $\theta\in\mathbb R^n$ be arbitrary weights. For $u\in\mathbb Z^n_{\ge0}$ let
--
--   $$h^*(u)=\min\Big\{\sum_{i\in\mathcal Q_0}\theta_i\,(u-My)_i \;:\; My\le u,\ y\in\mathbb Z^d_{\ge0},\ y_{\mathcal M_0}=0\Big\}.$$
--
--   Then for all $u,v\in\mathbb Z^n_{\ge0}$,
--
--   $$h^*(u+v)\le h^*(u)+h^*(v).$$
--
--   In particular, for the post-match queue $q^+$, the arrivals $A^\tau$ of one epoch and any $x\in[0,A^\tau]\cap\mathbb Z^n_{\ge 0}$, $h^*(q^++A^\tau)\le h^*(q^++x)+h^*(A^\tau-x)$, which is display (19) of the paper.
--
--   **Formalization Note** $\mathcal M_0$ and $\mathcal Q_0$ are given by a pair $(z,s)$ as $\mathcal M_0=\{m:z_m\le0\}$ and $\mathcal Q_0=\{j:s_j\le0\}$; no hypothesis on $\theta$ is needed.
-- source:
--   Kerimov, Ashlagi, Gurvich, Dynamic Matching: Characterizing and Achieving Constant Regret, SSRN 3824407 (version of Apr 15, 2023), App. B.1, p. 39, display (19): h*(q+ + A^tau) <= h*(q+ + x) + h*(A^tau - x) for all x in [0, A^tau]; also used in the proof of Lemma B.1, p. 42 (h*(q + x) <= h*(q) + h*(x)).

import Mathlib
import Definitions.hex_48.hex_f6.Def_ConstRegretMatch_Upper_Network
import Definitions.hex_4d.hex_a4.Def_ConstRegretMatch_Upper_SPP
import Definitions.hex_50.hex_d1.Def_ConstRegretMatch_Upper_Policy
import Definitions.hex_6f.hex_e9.Def_ConstRegretMatch_Upper_Resolving

namespace ConstRegretMatch.Upper

theorem eq_19_hstar_subadd {n d : ℕ} (N : MatchingNetwork n d) (z : Fin d → ℝ) (s : Fin n → ℝ)
    (θ : Fin n → ℝ) (u v : Fin n → ℕ) :
    hstar N z s θ (u + v) ≤ hstar N z s θ u + hstar N z s θ v := by sorry

end ConstRegretMatch.Upper
