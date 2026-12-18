-- Prove2me | Theorems.hex_6a.hex_f1.Thm_ShadowIncapacity_claim_physical_reconstruction
-- name    : ShadowIncapacity.claim_physical_reconstruction
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:21:14.010016+00:00
-- url     : https://prove2.me/theorems/6af1402c-2eb3-50cc-9357-996d57f1658c
-- title:
--   Unnumbered claim (Section 2) — physical reconstruction gives complete observable shadowing
-- statement:
--   (a) If $N=D\circ M$ for quantum channels $M:A\to E$ and $D:E\to B$, then $J=D^\dagger$ (Hilbert–Schmidt adjoint) is a shadow map: it satisfies (1) and (2), so $M$ provides complete observable shadowing of $N$. (b) In particular every antidegradable channel $N$ is completely shadowed by its complement $N^c$, for every isometric extension $V$ of $N$.
--
--   Differences from the source:
--   - encoding: quantum channels (CPTP maps) → functions on matrices satisfying IsChannel (complex-linear, CP for every reference Fin r, TP); reason: Lean convention; same instances
--   - encoding: N^c the complementary channel from a fixed isometric extension V of N (S1) → N := Tr_E V·V† (stinespringMap V) and N^c := Tr_B V·V† (stinespringComp V) for an arbitrary isometry V (Vᴴ V = 1) with any finite environment; reason: every channel has such a V and every full complement arises this way; the statement is made for each V, which covers the paper's fixed one
--   - encoding: every finite-dimensional reference system R → R = Fin r (ℂ^r) for every r : ℕ, as the first tensor factor; reason: every finite-dimensional Hilbert space is isomorphic to some ℂ^r; same instances
-- source:
--   arXiv:2607.24693v3, Unnumbered claim, Section 2 (physical reconstruction gives complete shadowing), p. 3

import Mathlib
import Definitions.hex_01.hex_53.Def_ShadowIncapacity_Orders

namespace ShadowIncapacity

open Matrix
open scoped ComplexOrder Kronecker BigOperators
open BenyOreshkov.AQEC (stinespringMap stinespringComp)

/-- **Unnumbered claim of Section 2** (arXiv:2607.24693v3, p. 3). (a) If `N = D ∘ M` for a
physical channel `D`, then `J = D†` (Hilbert–Schmidt adjoint) satisfies both conditions of complete
observable shadowing (it is a shadow map for `M` and `N`). (b) In particular, every antidegradable
channel `N` is completely shadowed by its complement `N^c` (for every isometric extension). -/
theorem claim_physical_reconstruction :
    (∀ {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype E]
      [DecidableEq E] (M : SOp A E) (D : SOp E B),
      IsChannel M → IsChannel D → IsShadowMap M (fun X => D (M X)) (hsAdj D)) ∧
    (∀ {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype E]
      [DecidableEq E] (V : Matrix (B × E) A ℂ),
      Vᴴ * V = 1 → IsAntidegradable (stinespringMap V) →
      CompleteShadowing (stinespringComp V) (stinespringMap V)) := by sorry

end ShadowIncapacity
