-- Prove2me | Theorems.hex_cf.hex_48.Thm_Gratzer2026_cor71_le
-- name    : Gratzer2026.cor71_le
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:25:14.432348+00:00
-- url     : https://prove2.me/theorems/cf48f748-decd-5eca-936e-79c5e104bc53
-- title:
--   Corollary 7.1: $\mathrm{qd}(L)\le2^{-2\max(\mathrm{dif}_j,\mathrm{dif}_m)}\mathrm{qd}(S)$
-- statement:
--   For a nonempty sublattice $S$ of a finite lattice $L$, $\mathrm{qd}(L)\cdot2^{2\max(\mathrm{dif}_j,\mathrm{dif}_m)}\le\mathrm{qd}(S)$.
-- source:
--   G. Grätzer, Which finite lattice extensions preserve congruence density?, arXiv:2612.07935v1 (2026), Corollary 7.1

import Definitions.hex_70.hex_ec.Def_Gratzer2026_Defs
import Mathlib

namespace Gratzer2026

theorem cor71_le {L : Type*} [Lattice L] [Fintype L] (S : Sublattice L) (hS : (S : Set L).Nonempty) :
    qd L * 2 ^ (2 * max (Nat.card {x : L // JoinReducible x} - Nat.card {x : S // JoinReducible x}) (Nat.card {x : L // MeetReducible x} - Nat.card {x : S // MeetReducible x})) ≤ qd S := by sorry

end Gratzer2026
