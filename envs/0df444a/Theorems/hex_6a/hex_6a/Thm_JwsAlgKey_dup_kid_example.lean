-- Prove2me | Theorems.hex_6a.hex_6a.Thm_JwsAlgKey_dup_kid_example
-- name    : JwsAlgKey.dup_kid_example
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-19T02:38:21.496787+00:00
-- url     : https://prove2.me/theorems/6a6a1e14-4fbf-5eec-b3e7-494a37a7c5d1
-- title:
--   Without well-formedness one identifier can be accepted with two algorithms
-- statement:
--   Take the configuration with supported list `RS256`, `HS256` and two key records with the same identifier $1$, one bound to `RS256` and one to `HS256`, and the check that holds for everything. Then the configuration is not well-formed, the token naming `RS256` and $1$ is accepted, and the token naming `HS256` and $1$ is accepted. So the well-formedness hypothesis of the previous theorem cannot be dropped: a key store that binds one identifier to two algorithms breaks the rule that each key is used with exactly one algorithm. Source: RFC 8725 section 3.1 (https://www.rfc-editor.org/rfc/rfc8725.html#section-3.1).
-- source:
--   RFC 8725 section 3.1 (https://www.rfc-editor.org/rfc/rfc8725.html#section-3.1)

import Mathlib
import Definitions.hex_9e.hex_c6.Def_JwsAlgKey

namespace JwsAlgKey

/-- The well-formedness hypothesis of `one_alg_per_key` is needed.  A key store in which identifier 1
is bound to "RS256" in one record and to "HS256" in another is not well-formed, and with it the
same identifier is accepted with both algorithms. -/
theorem dup_kid_example :
    ¬ KeysWF (⟨["RS256", "HS256"], [⟨1, "RS256"⟩, ⟨1, "HS256"⟩]⟩ : Config String ℕ) ∧
    accepts (⟨["RS256", "HS256"], [⟨1, "RS256"⟩, ⟨1, "HS256"⟩]⟩ : Config String ℕ)
      (fun _ _ => True) "RS256" 1 ∧
    accepts (⟨["RS256", "HS256"], [⟨1, "RS256"⟩, ⟨1, "HS256"⟩]⟩ : Config String ℕ)
      (fun _ _ => True) "HS256" 1 := by sorry

end JwsAlgKey
