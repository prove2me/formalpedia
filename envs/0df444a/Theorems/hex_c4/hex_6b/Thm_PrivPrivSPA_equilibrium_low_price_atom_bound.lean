-- Prove2me | Theorems.hex_c4.hex_6b.Thm_PrivPrivSPA_equilibrium_low_price_atom_bound
-- name    : PrivPrivSPA.equilibrium_low_price_atom_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T18:23:11.336743+00:00
-- url     : https://prove2.me/theorems/c46b1e18-2893-54f4-8c54-60d3d3a5a770
-- title:
--   An equilibrium bound on low bids at a specified value profile
-- statement:
--   Fix a bid floor $t$ in the bid space and a value profile $w$. In any equilibrium, under the joint law of values, signals and sampled bids, $$\Pr(v=w,\ \max_i b_i<t)\left(\sum_i w_i-\max_i w_i\right)\le Nt.$$ This estimate controls approximate extraction for bidders and allows arbitrary mixed strategies and ties.
-- source:
--   Liu et al., https://arxiv.org/pdf/2604.24530v2, Appendix F, Proposition 4.2, pp. 40–43. Quantitative reformulation of the threshold deviation and symmetry arguments.

import Theorems.hex_ab.hex_74.Thm_PrivPrivSPA_raise_bid_payoff
import Definitions.hex_90.hex_7a.Def_PrivPrivSPA_Game
open PrivPrivSPA MeasureTheory ProbabilityTheory
open scoped BigOperators

theorem PrivPrivSPA.equilibrium_low_price_atom_bound {N : ℕ} (hN : 2 ≤ N) (P : SymPrior N) (S : Fin N → Type) [∀ i, MeasurableSpace (S i)]
    (I : InfoStructure P S) (σ : (j : Fin N) → MixedStrategy (S j)) (hσ : I.IsBNE σ)
    (K : Kernel ((Fin N → ℝ) × ((j : Fin N) → S j)) (Fin N → ℝ)) [IsMarkovKernel K]
    (hK : ∀ p, K p = bidLaw σ p.2) (t : ℝ) (ht : t ∈ Set.Icc 0 P.vbar) (w : Fin N → ℝ) :
    (I.π ⊗ₘ K).real {z | z.1.1 = w ∧ maxv z.2 < t} * ((∑ i, w i)-maxv w) ≤ N*t := by sorry
