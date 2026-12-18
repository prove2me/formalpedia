-- Prove2me | Theorems.hex_9c.hex_15.Thm_ShadowIncapacity_corollary_S1
-- name    : ShadowIncapacity.corollary_S1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:21:08.738422+00:00
-- url     : https://prove2.me/theorems/9c156664-542b-53f3-8daa-7d24f0a9b11d
-- title:
--   Corollary S1 — anti-less-noisy channels have P⁽¹⁾ = Q⁽¹⁾ = 0 at every blocklength and P = Q = 0
-- statement:
--   Let $N=\operatorname{Tr}_EV\cdot V^\dagger$ be a channel with complementary channel $N^c=\operatorname{Tr}_BV\cdot V^\dagger$ ($V$ an isometric extension). If $N^c\succeq_{cRE}N$ (S14), then for every $n\ge1$, $P^{(1)}(N^{\otimes n})=Q^{(1)}(N^{\otimes n})=0$, and $P(N)=Q(N)=0$ (S15).
--
--   Differences from the source:
--   - encoding: N^c the complementary channel from a fixed isometric extension V of N (S1) → N := Tr_E V·V† (stinespringMap V) and N^c := Tr_B V·V† (stinespringComp V) for an arbitrary isometry V (Vᴴ V = 1) with any finite environment; reason: every channel has such a V and every full complement arises this way; the statement is made for each V, which covers the paper's fixed one
--   - reading: P, Q the operational unassisted capacities, identified with (S5), (S8) by the quoted coding theorems [29–31] → Pcap, Qcap := sup over n ≥ 1 of P⁽¹⁾(N^{⊗n})/n, Q⁽¹⁾(N^{⊗n})/n (EReal suprema); reason: the paper uses these formulas through quoted coding theorems it does not prove; for P this is the second form of (S8), for Q the limit (S5) equals the supremum by superadditivity
--   - encoding: S(E)_ω, I(U;E)_ω computed with the isometric extension V → S(E) computed as S(RB) of (id_R ⊗ N)(ψ_RA) for the canonical purification ψ_RA; reason: ω_RBE is pure, so S(E) = S(RB) for every V; same values
--   - encoding: a channel on a finite-dimensional Hilbert space H_A → an input type A with [Nonempty A]; reason: a Hilbert space carrying states has dimension ≥ 1; only the empty type, which has no states, is excluded
--   - encoding: N^{⊗n} on A^n = A_1 ⋯ A_n → tensorPow N n on the index type Fin n → A, defined on matrix units and extended linearly; reason: the standard product basis of H_A^{⊗n}; same instances
--   - encoding: P⁽¹⁾, Q⁽¹⁾ as the maximum over states (S4) and the supremum over finite ensembles {p(u), ρ^u}_{u∈U} (S7) → EReal suprema over density matrices, resp. over ensembles indexed by Fin k for every k : ℕ with weights ≥ 0 summing to 1; reason: every finite alphabet is in bijection with some Fin k; the maximum in (S4) is attained, so it equals the supremum; all values are real, so no junk value enters
--   - encoding: every finite-dimensional reference system R (in ⪰_cRE) → R = Fin r (ℂ^r) for every r : ℕ, as the first tensor factor; reason: every finite-dimensional Hilbert space is isomorphic to some ℂ^r; same instances
-- source:
--   arXiv:2607.24693v3, Corollary S1, p. S4, PDF 13

import Mathlib
import Definitions.hex_01.hex_53.Def_ShadowIncapacity_Orders

namespace ShadowIncapacity

open Matrix
open scoped ComplexOrder Kronecker BigOperators
open BenyOreshkov.AQEC (stinespringMap stinespringComp)

/-- **Corollary S1** (arXiv:2607.24693v3, p. S4). Let `N = Tr_E V · V†` be a channel with
complementary channel `N^c = Tr_B V · V†` from an isometric extension `V : H_A → H_B ⊗ H_E`.
If `N^c ⪰_cRE N` (S14), then for every `n ≥ 1`, `P^{(1)}(N^{⊗n}) = Q^{(1)}(N^{⊗n}) = 0`, and
`P(N) = Q(N) = 0` (S15). -/
theorem corollary_S1 {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] [Nonempty A]
    (V : Matrix (B × E) A ℂ) (hV : Vᴴ * V = 1)
    (hcre : CRE (stinespringComp V) (stinespringMap V)) :
    (∀ n : ℕ, 1 ≤ n →
      P1 (tensorPow (stinespringMap V) n) = 0 ∧ Q1 (tensorPow (stinespringMap V) n) = 0) ∧
    Pcap (stinespringMap V) = 0 ∧ Qcap (stinespringMap V) = 0 := by sorry

end ShadowIncapacity
