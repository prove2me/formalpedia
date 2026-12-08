-- Prove2me | Theorems.hex_51.hex_bc.Thm_PDPCPolar_lemma_3
-- name    : PDPCPolar.lemma_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:19:46.593945+00:00
-- url     : https://prove2.me/theorems/51bcbe4c-9737-5b41-b541-7e81ebf1665d
-- title:
--   Lemma 3: the truncated pure-loss channel is a PDPC and $-H(A|B)_\sigma\ge-H(A|B)_{\sigma^\prime}-4r^{d/2}g(\bar n/r^{d/2})-2h_2(r^{d/2})$
-- statement:
--   Let $\eta\in[0,1]$, $\bar n>0$ and $d$ a prime with $d>\bar n$. (a) Applied to $|\gamma^{(\bar n)}\rangle_{AB}$, the pure loss channel is a PDPC: its isometry (13) maps $\operatorname{span}\{|0\rangle,\dots,|d-1\rangle\}_B\otimes|0\rangle_E$ into $\operatorname{span}\{|b\rangle|e\rangle:b,e<d\}$, where it agrees with the PDPC isometry (7) with coefficients $\alpha_{x,y}$ ($x,y\in\mathbb F_d$ identified with Fock levels $<d$, $|\alpha_{x,y}|^2=\binom xy(1-\eta)^y\eta^{x-y}$ for $y\le x$ and $0$ otherwise), and these coefficients satisfy $\sum_y|\alpha_{x,y}|^2=1$. (b) Call the output $\sigma_{AB}$. With $r=\bar n/(\bar n+1)$,
--   $$-H(A|B)_\sigma\ge-H(A|B)_{\sigma'}-4r^{d/2}g(\bar n/r^{d/2})-2h_2(r^{d/2}),$$
--   where $\sigma'_{AB}=I_A\otimes N_B[\chi^{(\bar n)}_{AB}]$ and $-H(A|B)_{\sigma'}=H(B)_{\sigma'}-H(E)_{\sigma'}$ for the pure state $(I\otimes U_{BE})|\chi^{(\bar n)}\rangle|0\rangle_E$; both entropies are finite.
--
--   Differences from the source:
--   - reading: |α_{n,ℓ}|² = C(n,ℓ)(1−η)^ℓ η^{n−ℓ} (phases not printed) → α_{n,ℓ} = √(C(n,ℓ)(1−η)^ℓ η^{n−ℓ}) (real, nonnegative); reason: the standard beam-splitter amplitudes; the page fixes only the moduli
--   - reading: "the pure loss channel is a PDPC" when applied to |γ⟩ → (a): the Fock isometry keeps Fock levels < d, agrees there with the PDPC isometry of alphaTrunc, and alphaTrunc is normalized; reason: this is what being a PDPC on the support of the truncated input means; Fock level n < d is identified with n ∈ F_d
--   - encoding: −H(A|B)_{σ′} for the infinite-dimensional σ′ → S(σ′_B) − S(σ′_E) with the l²(ℕ) entropy DepolGaussian.vnEntropy, together with the conclusion that both are finite; reason: the proof uses −H(A|B)_{σ′} = H(B)_{σ′} − H(E)_{σ′} for the pure state; asserting finiteness rules out the toReal junk of an infinite value
-- source:
--   Mandal, Piveteau, Pfister, Renes, Efficient capacity-achieving entanglement generation with application to pure-loss Bosonic channels, arXiv:2610.03674v1, Lemma 3, p. 7

import Mathlib
import Definitions.hex_bd.hex_55.Def_DepolGaussian_Operators
import Definitions.hex_2f.hex_e3.Def_PDPCPolar_Basic
import Definitions.hex_c6.hex_d4.Def_PDPCPolar_PDPC
import Definitions.hex_0f.hex_fa.Def_PDPCPolar_PureLoss

open Matrix
open scoped ComplexOrder

namespace PDPCPolar

/-- arXiv:2610.03674v1, Lemma 3, p. 7.
Let `η ∈ [0, 1]`, `n̄ > 0` and `d` a prime with `d > n̄`. (a) Applied to `|γ^{(n̄)}⟩_AB` (inputs in
Fock levels `0, …, d−1`), the pure loss channel (13) is a PDPC: its isometry maps
`span{|0⟩, …, |d−1⟩}_B ⊗ |0⟩_E` into `span{|b⟩|e⟩ : b, e < d}`, and there it is the PDPC isometry (7)
with coefficients `α_{x,y}` (`|α_{x,y}|² = C(x,y)(1−η)^y η^{x−y}` for `y ≤ x`, else `0`), which are
normalized. (b) Call the output `σ_AB`. With `r = n̄/(n̄+1)`,
`−H(A|B)_σ ≥ −H(A|B)_{σ′} − 4 r^{d/2} g(n̄/r^{d/2}) − 2 h₂(r^{d/2})` (16), where
`σ′_AB = I_A ⊗ N_B[χ^{(n̄)}_AB]` for the two-mode squeezed state (15) and, for the pure state
`(I ⊗ U_BE)|χ^{(n̄)}⟩|0⟩`, `−H(A|B)_{σ′} = H(B)_{σ′} − H(E)_{σ′}` (entropies of the infinite-dimensional
marginals, both finite). -/
theorem lemma_3 (η nbar : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hn : 0 < nbar) (d : ℕ) [Fact d.Prime]
    (hd : nbar < d) :
    (IsPDPC (alphaTrunc η d) ∧
      (∀ x b e : ZMod d, kraus (alphaTrunc η d) e b x = (fockIsoAmp η x.val b.val e.val : ℂ)) ∧
      ∀ x b e : ℕ, x < d → fockIsoAmp η x b e ≠ 0 → b < d ∧ e < d) ∧
    DepolGaussian.vnEntropy (sigmaPrimeB η nbar) ≠ ⊤ ∧
    DepolGaussian.vnEntropy (sigmaPrimeE η nbar) ≠ ⊤ ∧
    (DepolGaussian.vnEntropy (sigmaPrimeB η nbar)).toReal -
        (DepolGaussian.vnEntropy (sigmaPrimeE η nbar)).toReal -
        4 * rLoss nbar ^ ((d : ℝ) / 2) * gfun (nbar / rLoss nbar ^ ((d : ℝ) / 2)) -
        2 * h2 (rLoss nbar ^ ((d : ℝ) / 2)) ≤
      negCondEnt (sigmaTrunc η nbar d) := by sorry

end PDPCPolar
