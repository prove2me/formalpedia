-- Prove2me | Theorems.hex_66.hex_b3.Thm_CityBCS_micali_sound
-- name    : CityBCS.micali_sound
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:32:23.519792+00:00
-- url     : https://prove2.me/theorems/66b3c5bc-3cdd-5a94-96d7-bc11bd8b4b3e
-- title:
--   Soundness of Micali's CS proofs
-- statement:
--   Let $P$ be a PCP with proof oracle $\{0,1\}^d\to R$, verifier randomness $Ch$, query sets of at most $\ell$ positions and soundness error $\varepsilon\ge0$. Micali's argument (the BCS compiler applied to $P$ as a one-round IOP) has soundness error at most
--   $$(q+1)\,\varepsilon+\frac{4\,T^2}{|R|},\qquad T=q+1+\ell d,$$
--   against every prover making at most $q$ queries to the random oracles $G$ and $H$.
-- source:
--   S. Micali, Computationally Sound Proofs, SIAM J. Comput. 30(4), 2000, https://doi.org/10.1137/S0097539795284959; E. Ben-Sasson, A. Chiesa, N. Spooner, Interactive Oracle Proofs, TCC 2016-B, https://eprint.iacr.org/2016/116 (Micali as the one-round case of BCS)

import Mathlib
import Definitions.hex_81.hex_7c.Def_CityBCS

namespace CityBCS

/-- **Micali's CS proofs.** If a PCP has soundness error `ε` and reads at most `ℓ`
positions, then every prover making at most `q` queries to `G` and `H` breaks Micali's
argument (the BCS compiler applied to the PCP as a one-round IOP) with probability at
most `(q + 1)·ε + 4·T²/|R|`, where `T = q + 1 + ℓ·d`. -/
theorem micali_sound {X R Ch : Type} [Fintype X] [Fintype R] [Fintype Ch] [DecidableEq X]
    [DecidableEq R] [DecidableEq Ch] {d : ℕ} (P : PCP X d R Ch) (ε : ℝ) (hε : 0 ≤ ε)
    (hP : P.Sound ε) (ℓ : ℕ) (hℓ : ∀ x c, (P.qset x c).card ≤ ℓ) (q : ℕ)
    (A : OAdv Unit ((R × R) ⊕ FSQ X R Ch 1) (R ⊕ Ch) (BCSProof X R Ch 1 d))
    (hA : A.Bounded q) :
    advBCS P.toIOP A ≤ ((q : ℝ) + 1) * ε +
      4 * ((q + 1 + ℓ * d : ℕ) : ℝ) ^ 2 / Fintype.card R := by
  sorry

end CityBCS
