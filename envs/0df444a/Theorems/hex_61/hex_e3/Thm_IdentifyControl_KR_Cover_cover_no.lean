-- Prove2me | Theorems.hex_61.hex_e3.Thm_IdentifyControl_KR_Cover_cover_no
-- name    : IdentifyControl.KR.Cover.cover_no
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:26:01.498217+00:00
-- url     : https://prove2.me/theorems/61e3e773-10d5-570c-9a52-4edee97cb775
-- title:
--   Soundness of the Khot–Regev cover against $t$-labelings
-- statement:
--   Soundness of the Khot–Regev cover construction (the NO direction of Theorem 3.2 of Khot and Regev: Lemma 3.6 with Claim 3.5, Lemma 3.8 with Claim 3.7).
--
--   Let $G$ be a Unique Games instance with alphabet $[N]$, $N\ge1$, at least one constraint and no constraint from a variable to itself, and let $H=H(G,\ell,L)$ be the cover construction. Let $t\ge1$ and $r>0$, and assume
--
--   $$
--   \ell\ge\frac2r,\qquad L\ge\max\Bigl(2,\ \frac{8t^2}{r}\Bigr),\qquad \mathrm{val}(G)<\frac{r^2}{128\,t^4L}.
--   $$
--
--   Then for every $t$-labeling $\Lambda$ of $H$ (each variable $x$ receives a set $\Lambda(x)$ of at most $t$ labels) and every set $X'$ of at least $r\,|V(H)|$ variables of $H$, some constraint $(x_1,x_2,\sigma)$ of $H$ with $x_1,x_2\in X'$ is violated by $\Lambda$: $\sigma(a)\notin\Lambda(x_2)$ for every $a\in\Lambda(x_1)$.
--
--   The proof follows Khot and Regev. If all constraints inside $X'$ were satisfied, then for every target variable $y$ of $G$ the sets of compatible labels at the slots pointing to $y$ pairwise intersect, and Claim 3.7 gives a label $c(y)$ lying in a $1/t$ fraction of them. Each variable of $X'$ then has a label agreeing with $c$ on many of its slots; by the birthday bound of Claim 3.5 most copies $h$ have a label agreeing with $c$ on a constant fraction of the half-edges leaving their source. A random cut of the variables of $G$ combines these labels with $c$ into a labeling of $G$ satisfying more than a $\frac{r^2}{128t^4L}$ fraction of the constraints.
--
--   This is the soundness half of the passage from the Unique Games Conjecture to the Strong Unique Games Conjecture.
-- source:
--   Khot, Regev, Vertex cover might be hard to approximate to within 2-epsilon, J. Comput. Syst. Sci. 74(3) (2008) 335-349; https://cs.nyu.edu/~khot/papers/vc_hard.pdf, Section 3, proof of Theorem 3.2 (pp. 6-8): soundness parts of Lemma 3.6 (Claim 3.5) and Lemma 3.8 (Claim 3.7)

import Mathlib
import Definitions.hex_14.hex_86.Def_IdentifyControl_KRCover

set_option autoImplicit false

namespace IdentifyControl.KR.Cover

theorem cover_no (G : UGInst) (ℓ L t : ℕ) (r : ℝ) (hN : 0 < G.N) (hM : 0 < G.edges.length)
    (hloop : ∀ e ∈ G.edges, e.1 ≠ e.2.1) (hℓ : 1 ≤ ℓ) (hL : 2 ≤ L) (ht : 1 ≤ t) (hr : 0 < r)
    (hℓr : 2 ≤ r * ℓ) (hLr : 8 * (t : ℝ) ^ 2 ≤ r * L)
    (hv : G.val < r ^ 2 / (128 * (t : ℝ) ^ 4 * L)) :
    ∀ Lt : Fin (H G ℓ L).n → Finset (Fin (H G ℓ L).N), (∀ y, (Lt y).card ≤ t) →
      ∀ X' : Finset (Fin (H G ℓ L).n), r * (H G ℓ L).n ≤ X'.card →
        ∃ e ∈ (H G ℓ L).edges, e.1 ∈ X' ∧ e.2.1 ∈ X' ∧ ∀ a ∈ Lt e.1, e.2.2 a ∉ Lt e.2.1 := by sorry

end IdentifyControl.KR.Cover
