-- Prove2me | Theorems.hex_c9.hex_f8.Thm_HighUncertHT_Game_betaStar_high_workload
-- name    : HighUncertHT.Game.betaStar_high_workload
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T09:11:13.508036+00:00
-- url     : https://prove2.me/theorems/c9f865b6-5763-58ab-bb5a-fdc005072d1b
-- title:
--   High-priority workload bound under the nonpreemptive $c\mu$ rule
-- statement:
--   This is the pathwise estimate behind Lemma 5: under the nonpreemptive $c\mu$ priority strategy, the high-priority workload is controlled by the high-priority net input since the last moment at which the server had no high-priority work to do.
--
--   Fix the $n$-th system, a sample path of the adversary's control in $(\Pi^n\times\mathbb R^L_+)^{\mathbb N}$, and let the server use the nonpreemptive $c\mu$ strategy $\beta^{*n}$, which gives priority to the higher type indices; type $1$ has the lowest priority. Write $J^{\ell}_k$ for the size of the $k$-th type-$\ell$ job, which arrives at time $k/n$, and $W^{\ell}_t=A^{\ell}_t-nB^{\ell}_t$ for the type-$\ell$ workload. Then for every $t\ge 0$ there are integers $0\le j\le\lfloor nt\rfloor$ and $0\le i\le\lfloor nt\rfloor$ such that
--
--   $$
--   \sum_{\ell=2}^{L} W^{\ell}_t\;\le\;\sum_{\ell=2}^{L}\ \sum_{k=j+1}^{\lfloor nt\rfloor} J^{\ell}_k\;-\;\big(\lfloor nt\rfloor-j\big)\;+\;1\;+\;J^{1}_{i+1}.
--   $$
--
--   Here $j/n$ is, up to $1/n$, the last time before $t$ at which the server either started a type-$1$ job or was idle. At such a time no high-priority work is present. From then until $t$ the server works at full rate on high-priority jobs, except while it finishes that type-$1$ job, of size $J^1_{i+1}$. This is the discrete analogue of the inequality $\sum_{\ell\ge2}(nB^{\ell}_\tau-nB^{\ell}_\theta)\ge n(\tau-\theta)-j_\theta$ used in the proof of Lemma 5. Combined with the heavy-traffic condition $\sum_\ell 1/\mu^\ell=1$, it shows that the high-priority workload is a maximal increment of a netput with negative drift $-1/\mu^1$, plus one job size.
--
--   **Formalization Note** Indices are $0$-based in the control path: `(a k).2 ℓ` is $J^\ell_{k+1}$, so the inner sum over `Finset.Ico j ⌊nt⌋₊` is the sum over $k=j+1,\dots,\lfloor nt\rfloor$.
-- source:
--   Atar, Castiel, Shadmi, Scheduling in the High-Uncertainty Heavy Traffic Regime, arXiv:2204.05733v1, proof of Lemma 5, pp. 21-22 (the bound on the effort of high-priority types between theta and tau, combined with (35))

import Mathlib
import Definitions.hex_77.hex_69.Def_HighUncertHT_Game_Setting
import Definitions.hex_bd.hex_49.Def_HighUncertHT_Game_System
import Definitions.hex_58.hex_91.Def_HighUncertHT_Game_Strategy
import Definitions.hex_f4.hex_5b.Def_HighUncertHT_Game_Priority

namespace HighUncertHT.Game

/-- Pathwise bound on the high-priority workload under the nonpreemptive cµ strategy `β^{*n}`
(the discrete form of the key inequality in the proof of Lemma 5, p. 22): at every time `t ≥ 0`
there are arrival indices `j ≤ ⌊nt⌋` (the high-priority jobs served before the last time the
server started a type-1 job or was idle) and `i ≤ ⌊nt⌋` (the type-1 job possibly in service then)
such that `Σ_{ℓ ≥ 2} W^ℓ_t ≤ Σ_{ℓ ≥ 2} Σ_{j < k ≤ ⌊nt⌋} J^ℓ_k - (⌊nt⌋ - j) + 1 + J^1_{i+1}`. -/
theorem betaStar_high_workload {L : ℕ} (S : Setting L) (n : ℕ) (hn : 1 ≤ n)
    (a : ControlPath L) (ha : a ∈ pathSpace S n) (t : ℝ) (ht : 0 ≤ t) :
    ∃ j i : ℕ, j ≤ ⌊(n : ℝ) * t⌋₊ ∧ i ≤ ⌊(n : ℝ) * t⌋₊ ∧
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ => ℓ ≠ S.first), workload n a (betaStar S n a) t ℓ ≤
        ∑ ℓ ∈ Finset.univ.filter (fun ℓ => ℓ ≠ S.first),
            ∑ k ∈ Finset.Ico j ⌊(n : ℝ) * t⌋₊, (a k).2 ℓ
          - ((⌊(n : ℝ) * t⌋₊ : ℝ) - j) + 1 + (a i).2 S.first := by sorry

end HighUncertHT.Game
