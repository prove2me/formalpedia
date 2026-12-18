-- Prove2me | Theorems.hex_76.hex_e9.Thm_IdentifyControl_VCG_vc_pigeonhole
-- name    : IdentifyControl.VCG.vc_pigeonhole
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:26:22.356154+00:00
-- url     : https://prove2.me/theorems/76e93344-5afe-5946-a90b-f12c6271fc89
-- title:
--   Pigeonhole step of Theorem 4.4: some $U_i$ is a vertex cover of size $< (2-\varepsilon/2)k$
-- statement:
--   Let $\bar G = (\bar V, \bar E)$ be an undirected graph and let $G$ be the vertex-cover gadget digraph of the proof of Theorem 4.4, with $\ell \ge 1$ copies and arcs $(v_i, t)$ for $v \in \bar V$, $i \in [\ell]$. Let $0 < \varepsilon < 2$, let $k \ge 1$ be an integer, and assume
--
--   $$
--   \ell \ge \frac{4|\bar E|}{\varepsilon}.
--   $$
--
--   Let $S'$ be a set of arcs of $G$ with $|S'| \le (2-\varepsilon)(|\bar E| + \ell k)$ such that for every $i \in [\ell]$ the set $U_i = \{v \in \bar V : (v_i, t) \in S'\}$ is a vertex cover of $\bar G$. Then there is an $i \in [\ell]$ for which $U_i$ is a vertex cover with
--
--   $$
--   |U_i| < \left(2 - \frac{\varepsilon}{2}\right) k .
--   $$
--
--   This is the pigeonhole step of the proof of Theorem 4.4, which turns a small identifying set of the gadget into a vertex cover within a factor $2 - \varepsilon/2$ of $k$. In the source, $k$ is the minimum vertex cover size and $|\bar E| = |E_s|$.
--
--   **Formalization Note** The graph $\bar G$ is `ends : Fin q → Fin p × Fin p` and the gadget is the definition `IdentifyControl_VCGadget`. The hypotheses $0 < \varepsilon < 2$, $k \ge 1$ and $\ell \ge 1$ are implicit in the source, where $\ell = \lceil 4|\bar E|/\varepsilon \rceil$ and $\bar G$ has at least one edge.
-- source:
--   Klimm and Matuschke, When to Identify Is to Control, arXiv:2602.16311v1, proof of Theorem 4.4, p. 11 (PDF 12): 'By the pigeonhole principle there must be an i such that |U_i| <= (2-eps)|E_s|/l + (2-eps)k < (2-eps/2)k'

import Mathlib
import Definitions.hex_63.hex_15.Def_IdentifyControl_VCGadget

set_option autoImplicit false
set_option synthInstance.maxSize 1024

namespace IdentifyControl.VCG

open Finset

theorem vc_pigeonhole {p q l : ℕ} (ends : Fin q → Fin p × Fin p) (ε : ℝ) (hε : 0 < ε)
    (hε2 : ε < 2) (k : ℕ) (hk : 1 ≤ k) (hl0 : 1 ≤ l) (hl : 4 * (q : ℝ) / ε ≤ l)
    (S' : Finset (Arc p q l)) (hcard : (S'.card : ℝ) ≤ (2 - ε) * (q + l * k))
    (hvc : ∀ i : Fin l, ∀ e : Fin q, aC (ends e).1 i ∈ S' ∨ aC (ends e).2 i ∈ S') :
    ∃ i : Fin l, (∀ e : Fin q, (ends e).1 ∈ univ.filter (fun v => (aC v i : Arc p q l) ∈ S') ∨
        (ends e).2 ∈ univ.filter (fun v => (aC v i : Arc p q l) ∈ S')) ∧
      (((univ.filter (fun v => (aC v i : Arc p q l) ∈ S')).card : ℕ) : ℝ) < (2 - ε / 2) * k := by sorry

end IdentifyControl.VCG
