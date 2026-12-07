-- Prove2me | Theorems.hex_c0.hex_ac.Thm_CityHBS2_hors_cover
-- name    : CityHBS2.hors_cover
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-06T17:04:06.083482+00:00
-- url     : https://prove2.me/theorems/c0acbcc5-34dc-5a25-bd7e-70ce954d5e64
-- title:
--   Subset resilience of a random function
-- statement:
--   Let $M$ be finite, $Q \subseteq M$ and $m \in M\setminus Q$. For a uniformly random $H : M \to [t]^k$,
--
--   $$\Pr_H\Big[\forall j\ \exists m'\in Q,\ \exists j':\ H(m')_{j'} = H(m)_j\Big] \le \Big(\frac{|Q|\,k}{t}\Big)^k.$$
--
--   This is the subset-resilience bound for HORS with a random message hash and one fixed target (Reyzin–Reyzin 2002): after $|Q|$ signatures at most $|Q|k$ of the $t$ secrets are revealed.
-- source:
--   https://eprint.iacr.org/2002/014

import Definitions.hex_58.hex_65.Def_CityHBS2
import Mathlib

open CityHBS

namespace CityHBS2

theorem hors_cover {M : Type} [Fintype M] [DecidableEq M] {t k : ℕ} (Q : Finset M) (m : M)
    (hm : m ∉ Q) :
    prob (fun H : M → Fin k → Fin t => ∀ j, ∃ m' ∈ Q, ∃ j', H m' j' = H m j) ≤
      ((Q.card * k : ℝ) / t) ^ k := by sorry

end CityHBS2
