-- Prove2me | Theorems.hex_4b.hex_75.Thm_CryptologyCity_schnorr_special_soundness
-- name    : CryptologyCity.schnorr_special_soundness
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-28T22:11:25.468994+00:00
-- url     : https://prove2.me/theorems/4b754b36-5e00-5b17-b992-58666f85b759
-- title:
--   Schnorr identification is special sound
-- statement:
--   Let $p$ be prime and let $g$ generate a group $G$ of order $p$. For all $h, a \in G$ and $e, z, e', z' \in \mathbb Z_p$, if the verifier for $h$ accepts both $(a, e, z)$ and $(a, e', z')$ and $e \ne e'$, then
--   $$h = g^{(z - z')(e - e')^{-1}}.$$
-- source:
--   Cryptology City, DLOG ⇒ Schnorr identification, https://cryptology.city/Reductions/dlog-to-schnorr-signatures-sch91 (Statement: special sound). Schnorr, J. Cryptology 1991, https://doi.org/10.1007/BF00196725.

import Definitions.hex_74.hex_6d.Def_CryptologyCity_DLogIdentification
open scoped ENNReal

namespace CryptologyCity

theorem schnorr_special_soundness {G : Type*} [Group G] [DecidableEq G] (g : G) (p : ℕ)
    [Fact p.Prime] (hg : IsCyclicGroupOfOrder g p) (h a : G) (e z e' z' : ZMod p)
    (h₁ : schnorrAccepts g h a e z = true) (h₂ : schnorrAccepts g h a e' z' = true)
    (hne : e ≠ e') :
    h = g ^ ((z - z') * (e - e')⁻¹).val := by sorry

end CryptologyCity
