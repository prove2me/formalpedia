-- Prove2me | Theorems.hex_55.hex_72.Thm_CatalyticNC2_slab_recursion
-- name    : CatalyticNC2.slab_recursion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T08:39:14.793995+00:00
-- url     : https://prove2.me/theorems/5572ccdd-c664-504b-821a-1f71ba172004
-- title:
--   Slab recursion: the translator of slab $\ell$ adds $h_\ell$ and makes $(4d-4)^\ell$ input scans
-- statement:
--   This is the correctness and the call count of the recursion across slabs, in abstract form.
--
--   Let $U$ be an $\mathbb{F}_2$-vector space, $d\ge 2$, and for every slab $\ell\ge 1$ and level $j$ let $A_{\ell,j}:U\times U\to U$ and $T_{\ell,j}:U\to U$ satisfy
--
--   1. (base level) $A_{\ell,1}(Y,v)=T_{\ell,1}(v)$;
--   2. (affine) $A_{\ell,j}(Y,v)=A_{\ell,j}(Y,0)+A_{\ell,j}(Y,r)+A_{\ell,j}(Y,r+v)$;
--   3. (pivot identity) $A_{\ell,j}(Y,v)+A_{\ell,j}(Y+T_{\ell,j-1}(v),v)=T_{\ell,j}(v)$ for $j\ge 2$.
--
--   Let $h_0\in U$ and $h_{\ell+1}=T_{\ell+1,d}(h_\ell)$. Then for every $\ell$ and every memory, the translator of slab $\ell$ changes the memory in exactly two ways:
--
--   $$R_{\ell+1}\ \text{becomes}\ R_{\ell+1}+h_\ell,\qquad\text{and the number of direct input scans grows by }(4d-4)^{\ell}.$$
--
--   All other buffers and all interior banks are left as they were.
--
--   With $d=b+1$ this is the source's count of $(4b)^L$ calls for $L$ slabs, together with exact restoration at every level of the recursion.
--
--   **Formalization Note** The translators and the memory are those of the abstract slab recursion; the operators are arbitrary functions subject to the three hypotheses.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 9, proof of Theorem 1, paragraph "Recursive slab oracles and accounting"

import Mathlib
import Definitions.hex_f8.hex_6c.Def_CatalyticNC2_Schedule
import Definitions.hex_11.hex_83.Def_CatalyticNC2_SlabRecursion

namespace CatalyticNC2

theorem slab_recursion {U : Type*} [AddCommGroup U] [Module (ZMod 2) U]
    (d : ℕ) (hd : 2 ≤ d) (A : ℕ → ℕ → U → U → U) (T : ℕ → ℕ → U → U) (h0 : U)
    (hbase : ∀ ℓ, 1 ≤ ℓ → ∀ (Y v : U), A ℓ 1 Y v = T ℓ 1 v)
    (haff : ∀ ℓ, 1 ≤ ℓ → ∀ (j : ℕ) (Y r v : U),
      A ℓ j Y v = A ℓ j Y 0 + A ℓ j Y r + A ℓ j Y (r + v))
    (hpivot : ∀ ℓ, 1 ≤ ℓ → ∀ j, 2 ≤ j → ∀ (Y v : U),
      A ℓ j Y v + A ℓ j (Y + T ℓ (j - 1) v) v = T ℓ j v)
    (ℓ : ℕ) (m : SlabMem U) :
    translate d A h0 ℓ m =
      { buf := Function.update m.buf (ℓ + 1) (m.buf (ℓ + 1) + slabVector d T h0 ℓ)
        bank := m.bank
        calls := m.calls + (4 * d - 4) ^ ℓ } := by sorry

end CatalyticNC2
