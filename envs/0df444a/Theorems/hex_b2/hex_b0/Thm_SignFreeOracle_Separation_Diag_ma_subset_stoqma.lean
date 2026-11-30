-- Prove2me | Theorems.hex_b2.hex_b0.Thm_SignFreeOracle_Separation_Diag_ma_subset_stoqma
-- name    : SignFreeOracle.Separation.Diag.ma_subset_stoqma
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:58:24.850696+00:00
-- url     : https://prove2.me/theorems/b2b06ed0-5632-454d-a88f-2595bdc46463
-- title:
--   $\mathrm{MA}^O\subseteq\mathrm{StoqMA}^O$ for the joined oracle
-- statement:
--   For every family of graph blocks $(G_m,\pi_m)_m$, relative to the joined oracle $O=\mathtt{joinedOracle}(G_\bullet,\pi_\bullet)$,
--   $$\mathrm{MA}^O\subseteq\mathrm{StoqMA}^O .$$
--
--   This is the containment half of Theorem 1.1. A stoquastic verifier for an MA verifier $V=\mathtt{maEnum}(i)$ makes one query to the simulation block of $O$ on the input wires, the witness wires and $|+\rangle$ ancillas used as random bits, and then dephases a $|+\rangle$ output wire exactly when the answer is "reject". Its acceptance probability is $\tfrac12+\tfrac12\sum_w|\psi_w|^2\Pr_r[V\text{ accepts }(x,w,r)]$, so thresholds $13/16$ and $11/16$ work.
-- source:
--   Hamoudi-Le Borgne-Teganahally Sridhara, Quantum Advantage with Sign-Free Proofs (arXiv 2601), Sec. 5 (MA is contained in StoqMA relative to any oracle; here via the simulation block)

import Definitions.hex_03.hex_5e.Def_SignFreeOracle_Separation_Diag
import Definitions.hex_0f.hex_d7.Def_SignFreeOracle_Separation_StoqMA

set_option autoImplicit false

namespace SignFreeOracle.Separation.Diag

open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation

theorem ma_subset_stoqma (Gs : (m : ℕ) → SimpleGraph (Fin (2 ^ m)))
    (πs : (m : ℕ) → Equiv.Perm (Fin (2 ^ m))) :
    MA (joinedOracle Gs πs) ⊆ StoqMA (joinedOracle Gs πs) := by sorry

end SignFreeOracle.Separation.Diag
