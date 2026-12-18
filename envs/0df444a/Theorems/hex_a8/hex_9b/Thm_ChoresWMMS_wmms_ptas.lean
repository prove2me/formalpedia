-- Prove2me | Theorems.hex_a8.hex_9b.Thm_ChoresWMMS_wmms_ptas
-- name    : ChoresWMMS.wmms_ptas
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:56:04.298957+00:00
-- url     : https://prove2.me/theorems/a89b5ae2-6990-54bf-9e8d-e60e01b2aab2
-- title:
--   A $(1+\epsilon)$-approximation of $\mathrm{WMMS}_i$ via the Hochbaum–Shmoys scheme
-- statement:
--   Computing agent $i$'s weighted maximin share is a makespan problem on related machines, so a $(1+\epsilon)$-approximation of $\mathrm{WMMS}_i$ is obtained from the Hochbaum–Shmoys approximation scheme (Appendix A.2).
--
--   Let $I$ be an instance with agents $1,\dots,n$ ($n\ge1$), positive weights $w_j$, and nonnegative costs. Fix an agent $i$ whose costs $v_i(e)$ are all positive. View every item $e$ as a job of size $v_i(e)$ and every agent $j$ as a machine of speed $w_j$. For an allocation $A$, the unfairness $\max_j v_i(A_j)/w_j$ is then exactly the makespan of the schedule $A$. Hence
--
--   $$
--   \mathrm{WMMS}_i = w_i\cdot\min_{A}\ \mathrm{makespan}(A).
--   $$
--
--   For every $\epsilon>0$ there is an integer $N\ge 2$ with the following property. Let $\sigma$ be the schedule output by the binary search of Hochbaum and Shmoys, driven by any resolution $D$ of the procedure all-pack at $\delta=1/N$ and run for $\lceil\log_2 n+\log_2(3/\epsilon)\rceil$ iterations. Then
--
--   $$
--   \mathrm{WMMS}_i\;\le\; w_i\cdot \mathrm{makespan}(\sigma)\;\le\;(1+\epsilon)\,\mathrm{WMMS}_i .
--   $$
--
--   This is the step "the values of $\mathrm{WMMS}_i$ can be computed via a PTAS" in the proof of Theorem 2: the numbers $\mu_i=w_i\cdot\mathrm{makespan}(\sigma)$ can replace the intractable $\mathrm{WMMS}_i$ in the linear program.
--
--   **Formalization Note.** The Hochbaum–Shmoys objects (`makespan`, `binarySearch`, `iterationCount`, `IsAllPackResolution`) are the published `HochbaumShmoys.Uniform` definitions. Positivity of agent $i$'s costs is the positivity of job sizes required there.
-- source:
--   arXiv:2510.06581v2, Appendix A.2 (Proof of Theorem 2), p. 29: WMMS_i equals minimum makespan on related machines and admits a PTAS [21] (Hochbaum-Shmoys 1988)

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model
import Definitions.hex_9b.hex_fe.Def_HochbaumShmoys_Uniform_BinarySearch
import Definitions.hex_e0.hex_be.Def_HochbaumShmoys_Uniform_AllPack

namespace ChoresWMMS

open HochbaumShmoys.Uniform

theorem wmms_ptas (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m)), I.Valid →
      ∀ i : Fin n, (∀ e, 0 < I.v i e) →
      ∀ D : (Fin m → ℝ) → (Fin n → ℝ) → Option (Fin m → Fin n), IsAllPackResolution N D →
        WMMS I i ≤ I.w i * makespan (I.v i) I.w
            (binarySearch D (I.v i) I.w (NeZero.pos n) (iterationCount n ε)) ∧
          I.w i * makespan (I.v i) I.w
            (binarySearch D (I.v i) I.w (NeZero.pos n) (iterationCount n ε)) ≤
            (1 + ε) * WMMS I i := by sorry

end ChoresWMMS
