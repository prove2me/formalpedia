-- Prove2me | Theorems.hex_95.hex_9c.Thm_IdentifyControl_gadget_extract
-- name    : IdentifyControl.gadget_extract
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:01:02.855213+00:00
-- url     : https://prove2.me/theorems/959c12ff-3066-548c-b541-f8a603621630
-- title:
--   Identifying sets contain a set cover of size $\le (|S|-k)/\ell$ (proof of Theorem 6.2)
-- statement:
--   Let $U = \{0, \dots, n-1\}$ be a ground set and $\mathcal S = \{T_0, \dots, T_{r-1}\}$ a family of subsets of $U$ whose union is $U$. Put $k = \lceil \log_2 n \rceil$ and $\ell = 2^k$, and let $E = \{e_{T,i} : T \in \mathcal S,\ i \in [\ell]\} \cup \{e'_j : 0 \le j < k\}$ be the coordinate set of the set-cover gadget. Let $X \subseteq \{0,1\}^E$ be the gadget point set: the points $\bar x^h$ ($0 \le h < \ell$), which are $0$ on every $e_{T,i}$ and carry the binary code of $h$ on $e'_0, \dots, e'_{k-1}$, together with the points $x^{u,i}$ ($u \in U$, $i \in [\ell]$), which carry the binary code of $u$ on the $e'_j$ and the indicator of $u \in T$ on $e_{T,i}$, and are $0$ on $e_{T,i'}$ for $i' \neq i$. A set $S \subseteq E$ is *identifying* for $X$ when any two distinct points of $X$ differ on some coordinate of $S$.
--
--   If $S$ is identifying for $X$, then some copy $i \in [\ell]$ yields a set cover $\mathcal C = \{T : e_{T,i} \in S\}$ of $U$ with
--
--   $$
--   \ell \cdot |\mathcal C| + k \le |S|.
--   $$
--
--   This is the lower-bound half of the gap argument in the proof of Theorem 6.2: by Claim 6.3 every slice $\mathcal S'_i = \{T : e_{T,i} \in S\}$ is a set cover and $S$ contains all $k$ coordinates $e'_j$, so a pigeonhole over the $\ell$ copies turns a small identifying set into a small set cover, of size at most $(|S| - k)/\ell$.
--
--   **Formalization Note** The family is `fam : Fin r → Finset (Fin n)`, the coordinates are `Arc n r = (Fin r × Fin ℓ) ⊕ Fin k`, and the point set is `Xsc fam` from the definition `IdentifyControl_SetCoverX`. The hypothesis `hcov` says that the whole family covers $U$, as the source assumes of a Set Cover instance.
-- source:
--   Klimm and Matuschke, When to Identify Is to Control, arXiv:2602.16311v1, proof of Theorem 6.2, pp. 18-19 (PDF 19-20): the slices S'_i are set covers, and the pigeonhole step

import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_be.hex_b9.Def_IdentifyControl_SetCoverX

set_option autoImplicit false

namespace IdentifyControl
open SCX

theorem gadget_extract {n r : ℕ} (fam : Fin r → Finset (Fin n)) (hcov : ∀ u : Fin n, ∃ T, u ∈ fam T)
    (S : Finset (Arc n r)) (hS : IsIdentifying (Xsc fam) S) :
    ∃ C : Finset (Fin r), (∀ u : Fin n, ∃ T ∈ C, u ∈ fam T) ∧ ll n * C.card + kk n ≤ S.card := by sorry

end IdentifyControl
