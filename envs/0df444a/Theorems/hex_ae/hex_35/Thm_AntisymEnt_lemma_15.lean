-- Prove2me | Theorems.hex_ae.hex_35.Thm_AntisymEnt_lemma_15
-- name    : AntisymEnt.lemma_15
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:04:12.25879+00:00
-- url     : https://prove2.me/theorems/ae35cd1c-45af-59c0-b722-ad202b2ba972
-- title:
--   Lemma 15 — the projectors (A2)-(A4) onto $V_{[1111]}$, $V_{[22]}\subset\mathrm{Sym}^2(\wedge^2)$ and $V_{[211]}=\wedge^2(\wedge^2)$
-- statement:
--   Let $d\ge3$, with $S_4$ permuting the factors $ABA'B'$ of $(\mathbb C^d)^{\otimes4}$. The projectors onto the subspaces $V_{[1111]}$, $V_{[22]}$ (embedded in $\mathrm{Sym}^2(\wedge^2)$) and $V_{[211]}$ (embedded in $\wedge^2(\wedge^2)$) of Lemma 14 are
--   $$P_{[1111]}=\tfrac1{24}\sum_{\pi\in S_4}\operatorname{sign}(\pi)\pi,\qquad P_{[22]}=\tfrac1{48}(e-(12))(e-(34))(e+(13))(e+(24))(e-(12))(e-(34)),$$
--   $$P_{[211]}=\tfrac14(e-(12))(e-(34))-P_{[1111]}-P_{[22]}.$$
--   That is: each $P_y$ is an orthogonal projection, they are pairwise orthogonal, $P_{[1111]}+P_{[22]}$ is the projector onto $\mathrm{Sym}^2(\wedge^2)$ and $P_{[211]}$ the projector onto $\wedge^2(\wedge^2)$, each range is $U(d)$-invariant and isomorphic to $V_y$, and $\operatorname{rank}P_y=\dim V_y$.
--
--   Differences from the source:
--   - reading: "the projectors onto the subspaces … embedded into Sym²(∧²) and ∧²(∧²)" → each P_y is a Hermitian idempotent; they are pairwise orthogonal; P_[1111] + P_[22] and P_[211] are the projectors onto Sym²(∧²) and ∧²(∧²); ran P_y is invariant and equivariantly isomorphic to V_y with rank P_y = dim V_y; reason: this spells out what it means for (A2)-(A4) to be the projectors onto the components of Lemma 14
--   - encoding: S₄ acting on ABA′B′ (left or right action unspecified) → (π v)(x) = v(x ∘ π); reason: the factors of (A3) are self-inverse and its halves commute, so (A2)-(A4) do not depend on the convention
-- source:
--   Christandl, Schuch, Winter, Entanglement of the Antisymmetric State, arXiv:0910.4151v5, Lemma 15, p. 19

import Mathlib
import Definitions.hex_ab.hex_b7.Def_AntisymEnt_Basic
import Definitions.hex_b4.hex_9f.Def_AntisymEnt_RepTheory

open Matrix
open scoped ENNReal ComplexOrder

namespace AntisymEnt

/-- **Lemma 15** (arXiv:0910.4151v5, p. 19, (A2)-(A4)). Let `d ≥ 3`, with `S₄` permuting the factors
`A B A' B'` of `(ℂ^d)^{⊗4}`. The operators `P_[1111] = (1/24) Σ_π sign(π) π`,
`P_[22] = (1/48)(e−(12))(e−(34))(e+(13))(e+(24))(e−(12))(e−(34))` and
`P_[211] = ¼(e−(12))(e−(34)) − P_[1111] − P_[22]` are pairwise orthogonal orthogonal projections;
`P_[1111] + P_[22]` is the projector onto `Sym²(∧²)` and `P_[211]` the projector onto `∧²(∧²)`;
each range is `U(d)`-invariant and isomorphic to `V_y` (the Young-symmetriser image of the diagram
`y`), and `rank P_y = dim V_y`. -/
theorem lemma_15 (d : ℕ) (hd : 3 ≤ d) :
    (∀ y : Diag, (projY d y).IsHermitian ∧ projY d y * projY d y = projY d y) ∧
    (∀ y y' : Diag, y ≠ y' → projY d y * projY d y' = 0) ∧
    proj1111 d + proj22 d = projSym2W d ∧ proj211 d = projAlt2W d ∧
    ∀ y : Diag, IsInvariant (UGroup d) (tensorAction 4 d) (ran (projY d y)) ∧
      RepIso (UGroup d) (tensorAction 4 d) (ran (projY d y))
        (tensorAction y.shape.sum d) (youngSpace y.shape d) ∧
      (projY d y).rank = Module.finrank ℂ (youngSpace y.shape d) := by sorry

end AntisymEnt
