-- Prove2me | Theorems.hex_d6.hex_0d.Thm_QNICNoGo_lemma_4_3
-- name    : QNICNoGo.lemma_4_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:43:57.05987+00:00
-- url     : https://prove2.me/theorems/d60da94c-6603-54db-b9bf-672ff8ae81a8
-- title:
--   Lemma 4.3: branch dominance, $\|X-Z\|_\diamond\le\varepsilon+4\sqrt\varepsilon$
-- statement:
--   Let $X,Z$ be completely positive, trace-nonincreasing maps with $Z\le X$, and let $\Theta$ be a retraction onto a downward-closed set $\mathcal M$ of completely positive maps. If $\|X-\Theta(Z)\|_\diamond\le\varepsilon$, then
--   $$\|X-Z\|_\diamond\le\varepsilon+4\sqrt\varepsilon.$$
--   In words: if a subchannel is close to the retraction of one of its branches, that branch dominates the subchannel. It yields randomness preservation (Lemma 4.2).
--
--   Differences from the source:
--   - reading: Θ a retraction (a supermap) → Θ physically realizable: Θ(N) = Y ∘ (N ⊗ 1_E) ∘ X with subchannels X, Y; reason: standing convention of p. 8 ("we are only concerned with physically realizable supermaps"); it gives the diamond-norm contractivity the proof uses
--   - encoding: maps L(AB) → L(CD) → maps between arbitrary finite registers α, β; reason: any finite register is a register product; same instances
-- source:
--   Spooner, Tromanhauser, On Removing Interaction from Quantum Proofs, arXiv:2609.38387v1, Lemma 4.3, p. 14

import Definitions.hex_99.hex_19.Def_QNICNoGo_Supermap

set_option autoImplicit false

open scoped Matrix ComplexOrder

namespace QNICNoGo

/-- **Lemma 4.3** (p. 14). Let `X, Z` be completely positive trace-nonincreasing maps with `Z ≤ X`,
and `Θ` a (physically realizable) retraction onto a downward-closed set `M` of completely
positive maps. If `‖X − Θ(Z)‖⋄ ≤ ε`, then `‖X − Z‖⋄ ≤ ε + 4√ε`. -/
theorem lemma_4_3 {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (X Z : LMap α β) (hX : IsSubchannel X) (hZ : IsSubchannel Z) (hZX : cpLE Z X)
    (Θ : SMap α β α β) (hΘ : PhysReal Θ) (Mset : Set (LMap α β))
    (hMcp : ∀ m ∈ Mset, IsCP m) (hret : IsRetraction Θ Mset) (hdown : DownClosed Mset)
    (ε : ℝ) (hε : dnorm (X - Θ Z) ≤ ε) :
    dnorm (X - Z) ≤ ε + 4 * Real.sqrt ε := by sorry

end QNICNoGo
