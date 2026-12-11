-- Prove2me | Theorems.hex_c3.hex_83.Thm_MFInterchange_chain_gap_eq_sector_gap
-- name    : MFInterchange.chain_gap_eq_sector_gap
-- status  : Proved
-- author  : @joaobasso
-- created : 2026-12-11T03:23:37.299646+00:00
-- url     : https://prove2.me/theorems/c3830bd4-bc7c-5620-a545-d373584978ef
-- title:
--   $\mathrm{gap}(L)=\mathrm{gap}(\mathcal L_{\rm loc}|_{\mathcal A_d})$: the Young diagram generator carries the spectrum of the symmetric sector
-- statement:
--   Setting of arXiv:2610.01987v2, Section 3. For $d\ge2$, $n\ge2$, $\beta>0$ and any Gell-Mann family, consider the local Davies generator $\mathcal L_{\rm loc}$ (Metropolis weight) restricted to the invariant sector
--
--   $$\mathcal A_d=\mathrm{comm}(S_n)\cap\mathrm{comm}(SU(d))=\mathrm{span}\{\Pi_\lambda:\lambda\in\Omega_{n,d}\}.$$
--
--   Let $L$ be the Young diagram generator with entries $L_{\lambda\to\mu}=\mathrm{Tr}(\Pi_\lambda\mathcal L_{\rm loc}(\Pi_\mu))/\mathrm{Tr}(\Pi_\lambda)$ (3.19). Then
--
--   $$\mathrm{gap}(L)=\mathrm{gap}\big(\mathcal L_{\rm loc}|_{\mathcal A_d}\big),$$
--
--   where $\mathrm{gap}$ is the smallest non-zero eigenvalue of the negated operator.
--
--   Reason (Corollary 3.4 and (3.20)): $\mathcal L_{\rm loc}(\Pi_\mu)=\sum_\lambda L_{\lambda\to\mu}\Pi_\lambda$. In the basis $\{\Pi_\lambda\}$ of $\mathcal A_d$, the restriction $\mathcal L_{\rm loc}|_{\mathcal A_d}$ is therefore represented by the transpose of $L$, which has the same eigenvalues. The equality is stated in Theorem 3.8 and Theorem D.9 of the paper.
-- source:
--   Escobar, Lin, Ragone, Stubbs, arXiv:2610.01987v2: Corollary 3.4 and Eqs. (3.19)–(3.20), p. 15; the identity gap(L) = gap(L_loc|A_d) as used in Theorem 3.8 (p. 17) and Theorem D.9 (p. 38).

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy

open Matrix Filter Topology

namespace MFInterchange

theorem chain_gap_eq_sector_gap (d n : ℕ) (hd : 2 ≤ d) (hn : 2 ≤ n) (G : GellMann d) (β : ℝ)
    (hβ : 0 < β) :
    DaviesMFHeis.matGap (chain G β n) = DaviesMFHeis.gapOn (Lloc G β n) (Ad d n) := by sorry

end MFInterchange
