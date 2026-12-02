-- Prove2me | Theorems.hex_62.hex_d2.Thm_LawlerCompress_TardyJobs_lemma_3_5_S
-- name    : LawlerCompress.TardyJobs.lemma_3_5_S
-- status  : Proved
-- author  : @ohnesorgefelix
-- created : 2026-12-02T11:42:03.224544+00:00
-- url     : https://prove2.me/theorems/62d24195-6e62-51b1-89bc-d3f6fbacd31d
-- title:
--   Lemma 3.5 with explicit space bound — backlink program and schedule extraction within recordStart + 3·m·(dmax+1)^(m−1)·Σ|c̄_j| + 2n cells
-- statement:
--   This is the constructive (backlink-program) part of Lemma 3.5 with the cell bound $S$ made **explicit**. There is a fixed call depth $D$ such that for every number of machines $m\ge 1$ there are constants $C,c>0$ (depending only on $m$) with the following property. For every EDD instance $I$ with $n\ge 1$ jobs there is a cell limit
--
--   $$S\;\le\;\mathrm{recordStart}(I)+3\cdot m\,(d_{\max}+1)^{m-1}\sum_{j=1}^{n}|\bar C_j|\;+\;2n,$$
--
--   where $\mathrm{recordStart}(I)$ is the first address of the sparse back-link record region (after the input header, the $(d_{\max}+1)^m$-entry table and its $3m(d_{\max}+1)^m$ auxiliary cells) and $\bar C_j$ is the set of canonical completion times of job $j$, such that, under the limits (word bound $B^c$, $S$ cells, depth $D$) of the fixed program `algorithm2BacklinkProgram`:
--
--   1. procedure 0, started on the encoded input, terminates within $\lfloor C g(1+\ln g)\rfloor$ steps, $g=n+d_{\max}^{m+1}$; and
--   2. from every state in which it terminates, procedure 1 terminates within $C(n+d_{\max}^m)$ further steps in a state that writes a complete schedule $\tau$ into a $2n$-cell output region lying within $S$ (cell $2j$: machine of job $j$, cell $2j+1$: its position in that machine's list), with on-time weight at least $\mathrm{algValue}(I)$.
--
--   Compared to `lemma_3_5`, the space envelope $S\le C(n+d_{\max}^m)+Cd_{\max}^{m+1}(1+\ln d_{\max})$ is replaced by the explicit, sharper count of the records the program actually allocates (at most $m(d_{\max}+1)^{m-1}|\bar C_j|$ candidate records of three cells per job $j$), and the intermediate `BacklinkReady`/record-preservation clauses and the pure existence clause are dropped. This explicit form is what is needed to rerun the program on relabelled instances in the proof of Theorem 1.1.
-- source:
--   Klaus Jansen, Björn Schumacher, Corinna Wambsganz, Compressing the Lawler-Moore Dynamic Program for Weighted Tardy Jobs, STOC 2027 submission #354 (October 2026), p. 8, Lemma 3.5 (and its proof, pp. 7–8: space of the sparse back-link records)

import Definitions.hex_2e.hex_14.Def_LawlerCompress_TardyJobs_Backlinks

set_option autoImplicit false

namespace LawlerCompress.TardyJobs

theorem lemma_3_5_S :
    ∃ D : ℕ, ∀ m : ℕ, 1 ≤ m → ∃ C c : ℕ, 0 < C ∧ 0 < c ∧
    ∀ I : Instance m, 1 ≤ I.n → EDD I →
      ∃ S : ℕ, S ≤ recordStart I +
          3 * (m * (dmax I + 1) ^ (m - 1) * ∑ j : Fin I.n, (cbar I j).card) + 2 * I.n ∧
        Light.Ends (limits I c S D) algorithm2BacklinkProgram 0 entry (start I)
          (timeBound I C) (fun σ₁ =>
            Light.Ends (limits I c S D) algorithm2BacklinkProgram 0 (.call 1 [] 0) σ₁
              (C * (I.n + dmax I ^ m)) (fun σ₂ =>
                ∃ τ : JobLists I, Schedule I τ ∧ OutputSchedule I S τ σ₂ ∧
                  algValue I ≤ onTimeWeight I τ)) := by sorry

end LawlerCompress.TardyJobs
