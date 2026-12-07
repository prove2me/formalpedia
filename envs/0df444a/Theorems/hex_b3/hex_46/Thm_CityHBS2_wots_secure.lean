-- Prove2me | Theorems.hex_b3.hex_46.Thm_CityHBS2_wots_secure
-- name    : CityHBS2.wots_secure
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-06T17:04:06.675947+00:00
-- url     : https://prove2.me/theorems/b3464074-2dc9-5298-83cc-917acb4de4b3
-- title:
--   Winternitz one-time signatures from one-way permutations
-- statement:
--   Let $f : X \to X$ be a bijection of a finite nonempty set, $w \ge 2$, $\ell_2 \ge 1$, $\ell_1(w-1) < w^{\ell_2}$ and $L = \ell_1+\ell_2$. In the Winternitz scheme the secret key is $sk \in X^L$, the public key is $(f^{w-1}(sk_i))_i$, and the signature on $m$ is $(f^{b_i}(sk_i))_i$ where $b = \mathrm{enc}(m)$ (message digits followed by checksum digits); verification checks $f^{w-1-b_i}(\sigma_i) = pk_i$. For every one-time forger $\mathcal{A}$ (one optional adaptive signing query),
--
--   $$\mathrm{Adv}^{\mathrm{ots}}(\mathcal{A}) \le L\cdot w\cdot \mathrm{Adv}^{\mathrm{inv}}_f(\mathcal{R}_{\mathcal{A}}),$$
--
--   where $\mathcal{R}_{\mathcal{A}}$ is the fixed black-box reduction that guesses a chain $i_0$ and position $c$, plants the challenge $y$ at position $c$ of chain $i_0$, and returns $f^{c-1-b'_{i_0}}(\sigma'_{i_0})$ from the forgery.
--
--   **Formalization note.** The scheme is an instance of the generic `CityHBS.OTS`; the reduction is `wotsRed`, fixed in the definition file.
-- source:
--   https://doi.org/10.1007/0-387-34805-0_21

import Definitions.hex_58.hex_65.Def_CityHBS2
import Mathlib

open CityHBS

namespace CityHBS2

theorem wots_secure {X : Type} [Fintype X] [Nonempty X] (f : X → X) (hf : Function.Bijective f)
    (w ℓ₁ ℓ₂ : ℕ) [NeZero w] [NeZero ℓ₂] (hw : 2 ≤ w) (hcs : ℓ₁ * (w - 1) < w ^ ℓ₂)
    (A : OTForger (wots f w ℓ₁ ℓ₂)) :
    advOTS (wots f w ℓ₁ ℓ₂) A ≤ (ℓ₁ + ℓ₂) * w * advInv f (wotsRed f w ℓ₁ ℓ₂ A) := by sorry

end CityHBS2
