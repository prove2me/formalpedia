-- Prove2me | Theorems.hex_73.hex_58.Thm_CityLPN_bkw_step
-- name    : CityLPN.bkw_step
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:30:55.272375+00:00
-- url     : https://prove2.me/theorems/735837d9-1e54-5c9e-8709-b2812cfe03e7
-- title:
--   BKW reduction step: the two-sample identity
-- statement:
--   Setting: all arithmetic is over $\mathbb{F}_2$; a noise sampler $N$ is a finite nonempty coin set with a map to $\mathbb{F}_2$, and $\tau = \Pr[\text{bit} = 1]$ is its rate; all probabilities are uniform averages over finite coin sets. Split the LPN secret as $(s_1, s_2) \in \mathbb{F}_2^{\kappa_1}\times\mathbb{F}_2^{\kappa_2}$ and take two independent LPN samples with $a$-vectors $(u, x)$, $(u', x')$ (uniform) and labels $y = \langle u, s_1\rangle + \langle x, s_2\rangle + e$, $y' = \langle u', s_1\rangle + \langle x', s_2\rangle + e'$, with $e, e'$ independent noise bits. Then (1) the sum $e + e'$ of two independent noise bits has rate $2\tau(1-\tau)$; and (2) for every test $T$, $$\Pr\bigl[u = u' \ \wedge\ T(x + x',\ y + y')\bigr] = 2^{-|\kappa_1|}\cdot \Pr\bigl[T(x'',\ \langle x'', s_2\rangle + e'')\bigr],$$ where $x''$ is uniform in $\mathbb{F}_2^{\kappa_2}$ and $e''$ is the sum of two independent noise bits. This is the two-sample core identity of the BKW reduction (conditioned on agreeing in the first block, the sum of two samples is a fresh LPN sample for $s_2$ with squared bias); it is not the table-based algorithm.
-- source:
--   A. Blum, A. Kalai, H. Wasserman, Noise-tolerant learning, the parity problem, and the statistical query model, J. ACM 2003, https://arxiv.org/abs/cs/0010022 (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_db.hex_ed.Def_CityLPN

namespace CityLPN

/-- **BKW reduction step** (cf. Blum–Kalai–Wasserman 2003). Take two
independent LPN samples with `a`-vectors `(u, x)` and `(u', x')` and secret `(s₁, s₂)`.
(1) The sum of two independent noise bits of rate `τ` has rate `2τ(1 - τ)`.
(2) For every test `T`, the probability that the blocks agree (`u = u'`) and the sum of the
two samples, restricted to the remaining coordinates, satisfies `T`, equals `2^(-|κ₁|)` times
the probability that a fresh LPN sample with secret `s₂` and noise `N.xor N` satisfies `T`. -/
theorem bkw_step (N : Noise) {κ₁ κ₂ : Type} [Fintype κ₁] [Fintype κ₂] [DecidableEq κ₁]
    [DecidableEq κ₂] (s₁ : κ₁ → ZMod 2) (s₂ : κ₂ → ZMod 2)
    (T : (κ₂ → ZMod 2) → ZMod 2 → Prop) :
    (N.xor N).rate = 2 * N.rate * (1 - N.rate) ∧
    prob (fun w : ((κ₁ → ZMod 2) × (κ₂ → ZMod 2) × N.NC) ×
        ((κ₁ → ZMod 2) × (κ₂ → ZMod 2) × N.NC) =>
        w.1.1 = w.2.1 ∧
          T (w.1.2.1 + w.2.2.1) (bkwLabel N s₁ s₂ w.1 + bkwLabel N s₁ s₂ w.2)) =
      (1 / 2 : ℝ) ^ Fintype.card κ₁ *
        prob (fun v : (κ₂ → ZMod 2) × (N.xor N).NC =>
          T v.1 (v.1 ⬝ᵥ s₂ + (N.xor N).bit v.2)) := by sorry

end CityLPN
