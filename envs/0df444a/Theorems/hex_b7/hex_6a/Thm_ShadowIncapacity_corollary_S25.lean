-- Prove2me | Theorems.hex_b7.hex_6a.Thm_ShadowIncapacity_corollary_S25
-- name    : ShadowIncapacity.corollary_S25
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:21:53.601599+00:00
-- url     : https://prove2.me/theorems/b76ac8bd-9b8b-5e8e-8518-4fe99fbc4352
-- title:
--   Corollary S25 — 𝒜ᶜ ⪰cRE 𝒜 (e.g. 𝒜 antidegradable) implies P(𝒜 ⊗ Λ) = Q(𝒜 ⊗ Λ) = 0
-- statement:
--   If a finite-dimensional channel $\mathcal A=\operatorname{Tr}_EV\cdot V^\dagger$ satisfies $\mathcal A^c\succeq_{cRE}\mathcal A$ for its complement $\mathcal A^c=\operatorname{Tr}_BV\cdot V^\dagger$, then $P(\mathcal A\otimes\Lambda)=Q(\mathcal A\otimes\Lambda)=0$ (S162). This includes every antidegradable $\mathcal A$: $P(\mathcal A\otimes\Lambda)=Q(\mathcal A\otimes\Lambda)=0$.
--
--   Differences from the source:
--   - encoding: N^c the complementary channel from a fixed isometric extension V of N (S1) → N := Tr_E V·V† (stinespringMap V) and N^c := Tr_B V·V† (stinespringComp V) for an arbitrary isometry V (Vᴴ V = 1) with any finite environment; reason: every channel has such a V and every full complement arises this way; the statement is made for each V, which covers the paper's fixed one
--   - reading: P, Q the operational unassisted capacities, identified with (S5), (S8) by the quoted coding theorems [29–31] → Pcap, Qcap := sup over n ≥ 1 of P⁽¹⁾(N^{⊗n})/n, Q⁽¹⁾(N^{⊗n})/n (EReal suprema); reason: the paper uses these formulas through quoted coding theorems it does not prove; for P this is the second form of (S8), for Q the limit (S5) equals the supremum by superadditivity
--   - encoding: S(E)_ω, I(U;E)_ω computed with the isometric extension V → S(E) computed as S(RB) of (id_R ⊗ N)(ψ_RA) for the canonical purification ψ_RA; reason: ω_RBE is pure, so S(E) = S(RB) for every V; same values
--   - encoding: a channel on a finite-dimensional Hilbert space H_A → an input type A with [Nonempty A]; reason: a Hilbert space carrying states has dimension ≥ 1; only the empty type, which has no states, is excluded
--   - encoding: every finite-dimensional reference system R (in ⪰_cRE) → R = Fin r (ℂ^r) for every r : ℕ, as the first tensor factor; reason: every finite-dimensional Hilbert space is isomorphic to some ℂ^r; same instances
-- source:
--   arXiv:2607.24693v3, Corollary S25, p. S28, PDF 37

import Mathlib
import Definitions.hex_01.hex_53.Def_ShadowIncapacity_Orders
import Definitions.hex_62.hex_72.Def_ShadowIncapacity_Qutrit

namespace ShadowIncapacity

open Matrix
open scoped ComplexOrder Kronecker BigOperators
open BenyOreshkov.AQEC (stinespringMap stinespringComp)

/-- **Corollary S25** (Stability under complete domination; arXiv:2607.24693v3, p. S28). If a
finite-dimensional channel `𝒜 = Tr_E V · V†` satisfies `𝒜^c ⪰_cRE 𝒜` (complement from the same
isometry `V`), then `P(𝒜 ⊗ Λ) = Q(𝒜 ⊗ Λ) = 0` (S162). This includes every antidegradable `𝒜`. -/
theorem corollary_S25 :
    (∀ {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype E]
      [DecidableEq E] [Nonempty A] (V : Matrix (B × E) A ℂ),
      Vᴴ * V = 1 → CRE (stinespringComp V) (stinespringMap V) →
      Pcap (tensorMap (stinespringMap V) Λ) = 0 ∧ Qcap (tensorMap (stinespringMap V) Λ) = 0) ∧
    (∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Nonempty A]
      (N : SOp A B), IsAntidegradable N →
      Pcap (tensorMap N Λ) = 0 ∧ Qcap (tensorMap N Λ) = 0) := by sorry

end ShadowIncapacity
