-- Prove2me | Theorems.hex_c0.hex_04.Thm_MixedPB_seq_phragmen_and_bos_anonymous
-- name    : MixedPB.seq_phragmen_and_bos_anonymous
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:58:49.80529+00:00
-- url     : https://prove2.me/theorems/c0041bad-c755-5bb2-b0e8-cc05a336b3e2
-- title:
--   Sequential Phragmén and BOS are anonymous
-- statement:
--   Let $I$ and $I'$ be participatory budgeting instances on the same voters and projects, with the same costs, whose ballots differ by a relabeling of the voters: $A'_i=A_{\tau(i)}$ for a permutation $\tau$ of $N$. Fix a budget $B$, a pre-selected set $P_0$ and a set $T$. Then, for every tie-breaking:
--
--   1. **Sequential Phragmén** (adapted, Appendix E): for all initial loads $(\pi_i)$, $T$ is an outcome on $I'$ with loads $(\pi_{\tau(i)})_i$ iff it is an outcome on $I$ with loads $(\pi_i)_i$;
--   2. **BOS** (Appendix E): for all initial voter budgets $(b_i)$, $T$ is an outcome on $I'$ with budgets $(b_{\tau(i)})_i$ iff it is an outcome on $I$ with budgets $(b_i)_i$.
--
--   So both rules are anonymous: relabeling voters together with their loads or budgets does not change the set of possible outcomes. Together with the anonymity of the pre-allocation methods, the mixed rules built from these rules treat voters symmetrically.
--
--   **Formalization Note** The relabeling is `τ : Fin n ≃ Fin n` with `I'.approvals i = I.approvals (τ i)` and `I'.cost = I.cost`; outcomes are `IsSeqPhragmenOutcome` and `IsBOSOutcome`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E (Adapting Other Rules: Sequential Phragmen; Method of Equal Shares with Bounded Overspending).

import Definitions.hex_c9.hex_f7.Def_MixedPB_SeqPhragmen
import Definitions.hex_67.hex_e2.Def_MixedPB_BOS

namespace MixedPB

theorem seq_phragmen_and_bos_anonymous {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I I' : Instance n P) (τ : Fin n ≃ Fin n)
    (happ : ∀ i, I'.approvals i = I.approvals (τ i)) (hcost : I'.cost = I.cost)
    (B : ℝ) (P₀ T : Finset P) :
    (∀ π : Fin n → ℝ, IsSeqPhragmenOutcome I' B (fun i => π (τ i)) P₀ T ↔
      IsSeqPhragmenOutcome I B π P₀ T) ∧
    (∀ b : Fin n → ℝ, IsBOSOutcome I' B (fun i => b (τ i)) P₀ T ↔ IsBOSOutcome I B b P₀ T) := by sorry

end MixedPB
