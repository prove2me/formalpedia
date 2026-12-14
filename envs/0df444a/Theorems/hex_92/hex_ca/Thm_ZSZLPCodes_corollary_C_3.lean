-- Prove2me | Theorems.hex_92.hex_ca.Thm_ZSZLPCodes_corollary_C_3
-- name    : ZSZLPCodes.corollary_C_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:33:57.828141+00:00
-- url     : https://prove2.me/theorems/92cab637-825a-594d-ad94-72e9a6d4dba0
-- title:
--   Corollary C.3 — $[G,G]=\langle x^{q-1}\rangle$, $|[G,G]|=\ell_1/\gcd(\ell_1,q-1)$ and the ZSZ distance bound
-- statement:
--   Let $\ell_1,\ell_2\ge1$ and $q\in\mathbb Z$ with $q^{\ell_2}\equiv1\pmod{\ell_1}$, and let $G=\mathrm{ZSZ}_{\ell_1,\ell_2,q}=\mathbb Z_{\ell_1}\rtimes_q\mathbb Z_{\ell_2}$ with generators $x,y$. Then
--
--   1. $[G,G]=\langle x^{q-1}\rangle$;
--   2. $|[G,G]|=\ell_1/\gcd(\ell_1,q-1)$;
--   3. for all nonzero $a,b\in\mathbb F_2[G]$, the code $H_{\mathrm{left}}=(L[a]\ L[b])$ has $d\le(\mathrm{wt}(a)+\mathrm{wt}(b))\,\ell_1/\gcd(\ell_1,q-1)$.
--
--   Here $\gcd(\ell_1,q-1)$ is the gcd of $\ell_1$ and $|q-1|$, so $q\equiv1$ (in particular $q=1$) gives $\gcd=\ell_1$ and $[G,G]$ trivial.
--
--   Differences from the source:
--   - encoding: ZSZ_{ℓ1,ℓ2,q} given by the presentation (5) → Mathlib SemidirectProduct Multiplicative (ZMod ℓ₁) ⋊ Multiplicative (ZMod ℓ₂), y^j acting by multiplication by q^j; ℓ₁, ℓ₂ ≥ 1 as NeZero; q^{ℓ₂} ≡ 1 as (q : ZMod ℓ₁)^ℓ₂ = 1; reason: the semidirect product realizes the presentation (5), with yxy⁻¹ = x^q
--   - reading: a, b in (71) (not restated in the corollary) → a, b nonzero; reason: the corollary specializes Theorem C.2, whose hypotheses are a, b nonzero
--   - reading: gcd(ℓ1, q − 1) for an integer q → Int.gcd ℓ₁ (q − 1), the gcd with |q − 1|; reason: q − 1 may be 0 or negative; the paper's remark that q = 1 gives trivial [G, G] fixes gcd(ℓ1, 0) = ℓ1
--   - encoding: (wt(a) + wt(b)) ℓ1 / gcd(ℓ1, q − 1) → (wt a + wt b) * (ℓ₁ / gcd) in ℕ; reason: gcd divides ℓ₁, so the natural division is exact
--   - encoding: d → codeDistance in ℕ∞; reason: Lean convention; no junk value 0
-- source:
--   Yifan Hong, Quantum LDPC codes with design rate 1/5 and good performance below 1000 physical qubits, arXiv:2607.27644v1, Corollary C.3, p. 52

import Mathlib
import Definitions.hex_21.hex_25.Def_ZSZLPCodes_GroupAlgebra
import Definitions.hex_74.hex_2d.Def_ZSZLPCodes_BinaryCodes
import Definitions.hex_58.hex_73.Def_ZSZLPCodes_TwoBlock
import Definitions.hex_fe.hex_80.Def_ZSZLPCodes_ZSZGroup

open Matrix

namespace ZSZLPCodes

/-- Corollary C.3 (arXiv:2607.27644v1, p. 52): for `G = ZSZ_{ℓ₁,ℓ₂,q} = Z_{ℓ₁} ⋊_q Z_{ℓ₂}`
(`ℓ₁, ℓ₂ ≥ 1`, `q^{ℓ₂} ≡ 1 mod ℓ₁`), `[G, G] = ⟨x^{q−1}⟩`, `|[G, G]| = ℓ₁ / gcd(ℓ₁, q − 1)`, and
for all nonzero `a, b ∈ F₂[G]`, `d ≤ (wt(a) + wt(b)) ℓ₁ / gcd(ℓ₁, q − 1)` for `H_left = (L[a] L[b])`.
`q : ℤ` and `gcd(ℓ₁, q − 1) = Int.gcd ℓ₁ (q − 1)` (so `q ≡ 1` gives `gcd = ℓ₁`). -/
theorem corollary_C_3 (ℓ₁ ℓ₂ : ℕ) [NeZero ℓ₁] [NeZero ℓ₂] (q : ℤ)
    (hq : (q : ZMod ℓ₁) ^ ℓ₂ = 1) :
    commutator (ZSZ ℓ₁ ℓ₂ q hq) = Subgroup.zpowers (zszX ℓ₁ ℓ₂ q hq ^ (q - 1)) ∧
      Nat.card (commutator (ZSZ ℓ₁ ℓ₂ q hq)) = ℓ₁ / Int.gcd (ℓ₁ : ℤ) (q - 1) ∧
      ∀ a b : GA (ZSZ ℓ₁ ℓ₂ q hq), a ≠ 0 → b ≠ 0 →
        codeDistance (Hleft a b) ≤
          (((wt a + wt b) * (ℓ₁ / Int.gcd (ℓ₁ : ℤ) (q - 1)) : ℕ) : ℕ∞) := by sorry

end ZSZLPCodes
