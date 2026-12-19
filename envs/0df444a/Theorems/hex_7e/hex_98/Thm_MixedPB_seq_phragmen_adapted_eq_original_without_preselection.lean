-- Prove2me | Theorems.hex_7e.hex_98.Thm_MixedPB_seq_phragmen_adapted_eq_original_without_preselection
-- name    : MixedPB.seq_phragmen_adapted_eq_original_without_preselection
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:20:46.92256+00:00
-- url     : https://prove2.me/theorems/7e98750e-75ec-5d06-9552-d6426b9e280c
-- title:
--   Adapted Seq-Phragmén = original Seq-Phragmén when $P_0=\emptyset$
-- statement:
--   Without pre-selected projects, the adapted Sequential Phragmén rule coincides with the original one.
--
--   The paper adapts Sequential Phragmén to a pre-selected set $P_0$ in two ways. A voter's contribution at time $t$ becomes $\max(0,t-\ell_i)$ instead of $t-\ell_i$. The load update becomes $\ell_i\leftarrow\max(\ell_i,t)$ instead of $\ell_i\leftarrow t$. These changes are needed because pre-allocation can give voters loads larger than the current time.
--
--   This theorem shows that the adaptation changes nothing when there is no pre-allocation. For every instance $I$, every budget $B$, and every final load vector $\ell^f$ and outcome $T$:
--
--   $$
--   \mathrm{SeqPhragmen}^{\mathrm{adapted}}_B:\ (0,\emptyset)\leadsto(\ell^f,T)
--   \quad\Longleftrightarrow\quad
--   \mathrm{SeqPhragmen}^{\mathrm{orig}}_B:\ (0,\emptyset)\leadsto(\ell^f,T).
--   $$
--
--   Both sides allow every tie-breaking. So the two rules have exactly the same runs from zero loads and the empty set, and in particular the same outcomes. The paper's adaptation is therefore a conservative extension of the original rule, and its results about adapted Sequential Phragmén with $P_0=\emptyset$ (such as the $1/n$-EJR+ and PJR+ guarantees) are statements about the original rule.
--
--   **Formalization Note** The original rule is `SeqPhragmenOrigRun` from the definition `MixedPB_SeqPhragmenOriginal`; the adapted rule is `SeqPhragmenRun` from `MixedPB_SeqPhragmen`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E (Sequential Phragmen paragraph: adapted affordability sum max(0, b_i - l_i) = c(p) vs original sum (b_i - l_i) = c(p))

import Definitions.hex_c9.hex_f7.Def_MixedPB_SeqPhragmen
import Definitions.hex_5e.hex_0a.Def_MixedPB_SeqPhragmenOriginal
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem seq_phragmen_adapted_eq_original_without_preselection {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B : ℝ) (ℓf : Fin n → ℝ) (T : Finset P) :
    SeqPhragmenRun I B (fun _ => 0) ∅ ℓf T ↔ SeqPhragmenOrigRun I B (fun _ => 0) ∅ ℓf T := by sorry

end MixedPB
