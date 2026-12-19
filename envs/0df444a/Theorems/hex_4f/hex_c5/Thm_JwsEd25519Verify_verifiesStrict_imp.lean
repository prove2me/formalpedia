-- Prove2me | Theorems.hex_4f.hex_c5.Thm_JwsEd25519Verify_verifiesStrict_imp
-- name    : JwsEd25519Verify.verifiesStrict_imp
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-19T09:20:30.248003+00:00
-- url     : https://prove2.me/theorems/4fc5eec3-4630-5ded-b41f-13e6c45126dd
-- title:
--   Ed25519: cofactorless acceptance implies cofactored acceptance
-- statement:
--   If the cofactorless check $[S]B=R+[k]A$ succeeds (with all decodings succeeding) then the cofactored check $[8][S]B=[8]R+[8][k]A$ succeeds, for any $H$, $pk$, $M$ and signature. The converse is false in general (small-order components of $R$ or $A$ are killed by $[8]$).
-- source:
--   RFC 8032 section 5.1.7 (https://www.rfc-editor.org/rfc/rfc8032.html#section-5.1.7) step 3

import Mathlib
import Definitions.hex_b3.hex_2b.Def_JwsEd25519Verify

namespace JwsEd25519Verify

open JwsEd25519Enc JwsEd25519Curve

/-- A signature that passes the cofactorless equation passes the cofactored one. -/
theorem verifiesStrict_imp (H : List Byte → ℕ) (pk M sig : List Byte)
    (h : VerifiesStrict H pk M sig) :
    Verifies H pk M sig := by sorry

end JwsEd25519Verify
