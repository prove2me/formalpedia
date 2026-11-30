-- Prove2me | Theorems.hex_8a.hex_5f.Thm_CryptologyCity_pedersen_binding
-- name    : CryptologyCity.pedersen_binding
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-28T04:17:54.700169+00:00
-- url     : https://prove2.me/theorems/8a5fb4e1-9c4e-49dc-ae26-9d4970d513bd
-- title:
--   Pedersen binding from DLOG: $\mathrm{Adv}^{\mathrm{bind}}_{\mathcal A} \le \mathrm{Adv}^{\mathrm{dl}}_{\mathcal B}$
-- statement:
--   Let $p$ be prime and let $g$ generate a finite group $G$ of order $p$. For every binding adversary $\mathcal A$ against the Pedersen commitment, define the DLOG adversary $\mathcal B(X)$. It outputs $0$ if $X = 1$, and otherwise runs $\mathcal A(X)$ and outputs $(m_0 - m_1)(r_1 - r_0)^{-1}$, computed from $\mathcal A$'s output $(c, (m_0, r_0), (m_1, r_1))$. Then
--   $$\mathrm{Adv}^{\mathrm{bind}}_{\mathcal A} \le \mathrm{Adv}^{\mathrm{dl}}_{\mathcal B}.$$
-- source:
--   Cryptology City, DLOG ⇒ Statistically hiding commitment, https://cryptology.city/Reductions/dlog-to-com-ped91 (Statement: binding; Sketch: reduction outputs 0 if X = 1, otherwise sets h = X). Pedersen, CRYPTO 1991, https://doi.org/10.1007/3-540-46766-1_9. Binding game: https://cryptology.city/Primitives/commitment-scheme#binding.

import Definitions.hex_a1.hex_be.Def_CryptologyCity_DLogCommitments
open scoped ENNReal

namespace CryptologyCity

theorem pedersen_binding {G : Type*} [Group G] [Fintype G] [DecidableEq G] (g : G) (p : ℕ)
    [Fact p.Prime] (hg : IsCyclicGroupOfOrder g p) (A : PedersenBindingAdversary G p) :
    pedersenBindingAdv g p A ≤
      dlogAdv g p (fun X => if X = 1 then PMF.pure 0 else
        (A X).map fun out => (out.2.1.1 - out.2.2.1) * (out.2.2.2 - out.2.1.2)⁻¹) := by sorry

end CryptologyCity
