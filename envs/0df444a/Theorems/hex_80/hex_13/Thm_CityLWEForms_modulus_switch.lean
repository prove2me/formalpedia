-- Prove2me | Theorems.hex_80.hex_13.Thm_CityLWEForms_modulus_switch
-- name    : CityLWEForms.modulus_switch
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:30:55.325868+00:00
-- url     : https://prove2.me/theorems/8013be9a-b961-50a7-8bae-6492a99ba86c
-- title:
--   Modulus switching: noise bound and parity preservation for odd moduli
-- statement:
--   Let $q,p$ be odd positive integers and write $[x]_r$ for the centred residue of an integer $x$ modulo $r$. For an integer $c$ let $\mathsf{mswitch}_{q,p}(c)$ be $\lfloor pc/q\rfloor$ or $\lfloor pc/q\rfloor+1$, whichever has the parity of $c$.
--
--   1. For every integer $c$: $\bigl|\mathsf{mswitch}_{q,p}(c)-\tfrac pq c\bigr|\le1$ and $\mathsf{mswitch}_{q,p}(c)\equiv c\pmod 2$.
--   2. Let $c,c',s\in\mathbb Z^N$ with $|c'_i-\tfrac pq c_i|\le1$ and $c'_i\equiv c_i\pmod2$ for all $i$, and suppose $\bigl|[\langle c,s\rangle]_q\bigr|<\tfrac q2-\tfrac qp\|s\|_1$. Then
--
--   $$
--   [\langle c',s\rangle]_p\equiv[\langle c,s\rangle]_q\pmod 2\qquad\text{and}\qquad\bigl|[\langle c',s\rangle]_p\bigr|\le\frac pq\,\bigl|[\langle c,s\rangle]_q\bigr|+\|s\|_1.
--   $$
--
--   This is the deterministic core of modulus switching in leveled homomorphic encryption: a ciphertext $c$ under modulus $q$ becomes a ciphertext $c'$ under the smaller modulus $p$ whose noise is scaled by $p/q$ up to an additive $\|s\|_1$, with the plaintext bit (the parity of the noise) preserved.
--
--   **Formalization Note** All inequalities are stated over $\mathbb Z$ with denominators cleared: $|qc'_i-pc_i|\le q$, $2p\,|[\langle c,s\rangle]_q|+2q\|s\|_1<pq$, and $q\,|[\langle c',s\rangle]_p|\le p\,|[\langle c,s\rangle]_q|+q\|s\|_1$. The centred residue is `Int.bmod`. The source states the final bound with strict inequality; $\le$ is what "within $1$" gives.
-- source:
--   cf. Z. Brakerski, C. Gentry, V. Vaikuntanathan, (Leveled) fully homomorphic encryption without bootstrapping, ITCS 2012, https://eprint.iacr.org/2011/277 — the modulus-switching lemma; modulus switching originates in Z. Brakerski, V. Vaikuntanathan, Efficient fully homomorphic encryption from (standard) LWE, FOCS 2011, https://eprint.iacr.org/2011/344 (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_78.hex_c8.Def_CityLWEForms

open Matrix

namespace CityLWEForms

/-- Modulus switching (cf. BGV12). Let `q, p` be odd moduli.
(1) `mswitch q p c` is within `1` of `(p/q) c` and has the parity of `c`.
(2) If `c'` is coordinatewise within `1` of `(p/q) c` and congruent to `c` modulo `2`, and the
centred residue `e = [⟨c, s⟩]_q` satisfies `|e| < q/2 - (q/p) ‖s‖₁`, then the centred residue
`e' = [⟨c', s⟩]_p` satisfies `e' ≡ e (mod 2)` and `|e'| ≤ (p/q) |e| + ‖s‖₁`. -/
theorem modulus_switch {N : ℕ} (q p : ℕ) (hq : q % 2 = 1) (hp : p % 2 = 1) :
    (∀ c : ℤ, |(q : ℤ) * mswitch q p c - p * c| ≤ q ∧ mswitch q p c % 2 = c % 2) ∧
    ∀ c c' s : Fin N → ℤ,
      (∀ i, |(q : ℤ) * c' i - p * c i| ≤ q) → (∀ i, c' i % 2 = c i % 2) →
      2 * (p : ℤ) * |Int.bmod (c ⬝ᵥ s) q| + 2 * q * ∑ i, |s i| < p * q →
      Int.bmod (c' ⬝ᵥ s) p % 2 = Int.bmod (c ⬝ᵥ s) q % 2 ∧
        (q : ℤ) * |Int.bmod (c' ⬝ᵥ s) p| ≤ p * |Int.bmod (c ⬝ᵥ s) q| + q * ∑ i, |s i| := by sorry

end CityLWEForms
