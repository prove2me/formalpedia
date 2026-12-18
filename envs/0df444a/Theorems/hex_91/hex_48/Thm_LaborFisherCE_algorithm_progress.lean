-- Prove2me | Theorems.hex_91.hex_48.Thm_LaborFisherCE_algorithm_progress
-- name    : LaborFisherCE.algorithm_progress
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:24:26.778502+00:00
-- url     : https://prove2.me/theorems/9148208b-7206-576d-97b5-517ea6351449
-- title:
--   Every nonterminal state of Algorithm 1 admits a transition
-- statement:
--   In a linear labor market satisfying the standing assumptions and Assumption 1, run Algorithm 1 with a positive stopping threshold and $0<\lambda<1$. For each reachable nonterminal state $s$,
--   $$
--   \exists s'\quad s\longrightarrow s'.
--   $$
--   In particular the proportional price increase can encounter a first new optimal edge whenever the algorithm enters its price-update phase.
-- source:
--   Chaudhury, Kroer, Mehta, Nan and Yang, https://arxiv.org/pdf/2606.15060v1, Section 4 pp. 12–13, Lemma 3, Appendix D.2 p. 31 (price phase cannot stall).

import Definitions.hex_e7.hex_1d.Def_LaborFisherCE_Algorithm1
open LaborFisherCE Finset

theorem LaborFisherCE.algorithm_progress {n m k} (M : LinearMarket n m k) (hm : M.Standing) (ha : M.Assumption1)
    (eps lam : ℝ) (heps : 0<eps) (hlam : 0<lam) (hlam' : lam<1) (s : AlgState n m k)
    (hs : Reachable M eps lam s) (hd : s.phase ≠ Phase.done) : ∃ s', Step M eps lam s s' := by sorry
