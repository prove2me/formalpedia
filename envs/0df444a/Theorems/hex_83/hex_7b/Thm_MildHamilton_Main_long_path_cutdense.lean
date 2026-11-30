-- Prove2me | Theorems.hex_83.hex_7b.Thm_MildHamilton_Main_long_path_cutdense
-- name    : MildHamilton.Main.long_path_cutdense
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:07:45.740731+00:00
-- url     : https://prove2.me/theorems/837bf62a-105c-5102-9b62-cc8815bcf29e
-- title:
--   Long paths from any vertex in a cut-dense graph (depth-first search)
-- statement:
--   Let $F$ be a graph that is $p$-cut-dense on a finite vertex set $Q$, with $p>0$, and suppose every vertex of $Q$ has at most $\Delta$ neighbours in $Q$. Let $x\in Q$ and let $\ell\ge1$ be an integer with
--   $$2\ell\le|Q|,\qquad 8\Delta\ell\le p|Q|^2 .$$
--   Then $F$ contains a path inside $Q$ with exactly $\ell$ vertices starting at $x$.
--
--   The proof runs depth-first search from $x$: at the moment when twice the number of finished vertices plus the length of the stack equals $|Q|$, the finished set $S$ sends edges only to the stack, so cut density forces the stack, which is a path from $x$, to be long.
--
--   This lemma supplies the short path of prescribed length that the proof of Theorem 1.3 (p. 12) uses to repair divisibility: the number of vertices outside the router must be a multiple of the router order.
-- source:
--   Muyesser, Hamiltonicity of mildly pseudorandom regular graphs, STOC 2027 submission #233, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/233.pdf, divisibility repair sketched on p. 12 of the proof of Theorem 1.3

import Mathlib
import Definitions.hex_69.hex_7e.Def_MildHamilton_Main_Spectral
import Definitions.hex_8b.hex_99.Def_MildHamilton_Main_Assembly
import Definitions.hex_03.hex_19.Def_ExplicitExpanders_Attach_IsNDLambda

namespace MildHamilton.Main

/-- A depth-first-search lemma: in a graph `F` that is `p`-cut-dense on `Q` (`p > 0`) with at most `Δ`
neighbours inside `Q` per vertex of `Q`, every `x ∈ Q` starts a path inside `Q` with exactly `ℓ`
vertices, whenever `2 ℓ ≤ |Q|` and `8 Δ ℓ ≤ p |Q|²`. -/
theorem long_path_cutdense {V : Type*} [Fintype V] [DecidableEq V] (F : SimpleGraph V) (Q : Finset V)
    (p Δ : ℝ) (hp : 0 < p) (hcut : CutDenseOn F Q p) (hdeg : ∀ v ∈ Q, (nbrCount F v Q : ℝ) ≤ Δ)
    (x : V) (hx : x ∈ Q) (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓQ : 2 * ℓ ≤ Q.card)
    (hℓ : 8 * Δ * ℓ ≤ p * (Q.card : ℝ) ^ 2) :
    ∃ l : List V, l.head? = some x ∧ l.length = ℓ ∧ l.Nodup ∧ l.IsChain F.Adj ∧ ∀ v ∈ l, v ∈ Q := by
  sorry

end MildHamilton.Main
