-- Prove2me | Theorems.hex_49.hex_e3.Thm_CryptologyCity_schnorr_correct
-- name    : CryptologyCity.schnorr_correct
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-28T22:04:00.223139+00:00
-- url     : https://prove2.me/theorems/49e3c29b-ec15-5d09-af7d-88e432f1f7c8
-- title:
--   Schnorr identification is perfectly correct
-- statement:
--   Let $g$ generate a group $G$ of order $p \ge 1$. For all $x, r, e \in \mathbb Z_p$, the Schnorr verifier for $h = g^x$ accepts $(g^r, e, r + ex)$, that is, $g^{r + ex} = g^r h^e$.
-- source:
--   Cryptology City, Schnorr identification ⇒ non-trivial canonical identification, https://cryptology.city/Reductions/schnorr-identification-protocol-to-non-trivial-canonical-identification-scheme (perfectly correct, since g^{r+ex} = g^r (g^x)^e). Protocol: https://cryptology.city/Primitives/identification-scheme#schnorr-identification-protocol.

import Definitions.hex_74.hex_6d.Def_CryptologyCity_DLogIdentification
open scoped ENNReal

namespace CryptologyCity

theorem schnorr_correct {G : Type*} [Group G] [DecidableEq G] (g : G) (p : ℕ) [NeZero p]
    (hg : IsCyclicGroupOfOrder g p) (x r e : ZMod p) :
    schnorrAccepts g (g ^ x.val) (g ^ r.val) e (r + e * x) = true := by sorry

end CryptologyCity
