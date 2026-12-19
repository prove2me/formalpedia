-- Prove2me | Theorems.hex_56.hex_23.Thm_ConstructiveBundling_lemma_4
-- name    : ConstructiveBundling.lemma_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:32:57.820626+00:00
-- url     : https://prove2.me/theorems/56234d12-a8bd-554e-9fcf-961c19e390d8
-- title:
--   Lemma 4 — the crossing-point test (crossing points read as least / greatest)
-- statement:
--   Under Assumption 2, for $b, b', b''$ with $\varphi(b,\underline t) < \varphi(b',\underline t) < \varphi(b'',\underline t)$ and $\varphi(b,\overline t) > \varphi(b',\overline t) > \varphi(b'',\overline t)$, let $t_{bb'}$ be the least $t \in T$ with $\varphi(b,t) = \varphi(b',t)$ and $t_{b'b''}$ the greatest $t \in T$ with $\varphi(b',t) = \varphi(b'',t)$. Then $b'$ is very weakly dominated by a convex combination of $b$ and $b''$ if and only if $t_{bb'} \le t_{b'b''}$. The standing assumptions of Section 2 (density, $C^1$ values with $v(\emptyset,\cdot)=0$, (S1), (S2)) are in force.
--
--   Differences from the source:
--   - encoding: standing assumptions of Section 2, stated once on pp. 5–6 → explicit hypothesis Standing (continuous positive density on T with t̲ < t̄, C¹ values with v(∅, ·) = 0, (S1), (S2)); reason: the paper's standing assumptions made explicit; same instances
--   - encoding: v_t(b, t) = ∂v(b, t)/∂t in ϕ → derivWithin (v b) (Icc t̲ t̄) t; reason: v(b, ·) is C¹ on T; one-sided at the endpoints and the ordinary derivative inside, so the same ϕ
--   - encoding: goods {1,…,n}, bundles 2^{1,…,n}, lotteries ∆(B) → Fin n, Finset (Fin n), weight vectors in stdSimplex ℝ (Finset (Fin n)), point masses for deterministic bundles; reason: the same objects
--   - reading: "the intersection" t_bb′ of ϕ(b, ·) and ϕ(b′, ·) and t_b′b′′ of ϕ(b′, ·) and ϕ(b′′, ·), claimed well defined and unique → t_bb′ the least point of T where ϕ(b, ·) = ϕ(b′, ·), t_b′b′′ the greatest point where ϕ(b′, ·) = ϕ(b′′, ·); reason: under Assumption 2 the crossing sets can be intervals (DISPROOF.md: crossing sets both [0.4, 0.6], choosing t_bb′ = 0.6, t_b′b′′ = 0.4 breaks the iff); with the least/greatest points b′ is undominated iff it is the strict maximum on (t_b′b′′, t_bb′), and the reading is the printed statement when the crossings are unique
-- source:
--   Feng, A Constructive Characterization of Optimal Bundling, arXiv:2502.07863v4, Lemma 4, p. 36, PDF p. 38

import Mathlib
import Definitions.hex_e0.hex_70.Def_ConstructiveBundling_Model
import Definitions.hex_97.hex_7f.Def_ConstructiveBundling_Assumptions
import Definitions.hex_c8.hex_a1.Def_ConstructiveBundling_Dominance

namespace ConstructiveBundling

/-- **Lemma 4** (arXiv:2502.07863v4, Lemma 4, p. 36). Under Assumption 2, for `b, b′, b′′ ∈ B` such that
`ϕ(b, t̲) < ϕ(b′, t̲) < ϕ(b′′, t̲)` and `ϕ(b, t̄) > ϕ(b′, t̄) > ϕ(b′′, t̄)`, let `t_{bb′}` be the intersection
of `ϕ(b, ·)` and `ϕ(b′, ·)` and `t_{b′b′′}` the intersection of `ϕ(b′, ·)` and `ϕ(b′′, ·)`. Then `b′` is
very weakly dominated by a convex combination of `b` and `b′′` if and only if `t_{bb′} ≤ t_{b′b′′}`.

**Formalization Note** The intersection points need not be unique under Assumption 2; `t_{bb′}` is
the least point of `T` where `ϕ(b, ·) = ϕ(b′, ·)` and `t_{b′b′′}` the greatest point of `T` where
`ϕ(b′, ·) = ϕ(b′′, ·)`. When the intersections are unique this is the printed statement. The standing
assumptions of Section 2 are in force. -/
theorem lemma_4 {n : ℕ} (tlo thi : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ) (hS : Standing tlo thi f v) (hA2 : Assumption2 tlo thi f v)
    (b b' b'' : Bundle n)
    (hlo1 : virtualValue tlo thi f v b tlo < virtualValue tlo thi f v b' tlo)
    (hlo2 : virtualValue tlo thi f v b' tlo < virtualValue tlo thi f v b'' tlo)
    (hhi1 : virtualValue tlo thi f v b' thi < virtualValue tlo thi f v b thi)
    (hhi2 : virtualValue tlo thi f v b'' thi < virtualValue tlo thi f v b' thi)
    (t1 t2 : ℝ)
    (ht1 : IsLeast {t | t ∈ (typeSpace tlo thi) ∧ virtualValue tlo thi f v b t = virtualValue tlo thi f v b' t} t1)
    (ht2 : IsGreatest {t | t ∈ (typeSpace tlo thi) ∧ virtualValue tlo thi f v b' t = virtualValue tlo thi f v b'' t} t2) :
    VeryWeaklyDominatedBy tlo thi f v {b, b''} (pointMass b') ↔ t1 ≤ t2 := by sorry

end ConstructiveBundling
