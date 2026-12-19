-- Prove2me | Theorems.hex_cb.hex_ee.Thm_JwsAlgKey_accepts_mono_supported
-- name    : JwsAlgKey.accepts_mono_supported
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-19T02:35:43.095013+00:00
-- url     : https://prove2.me/theorems/cbee9a0f-d41a-5a90-ae77-d4281e3c71b1
-- title:
--   Narrowing the supported algorithm list cannot enlarge acceptance
-- statement:
--   Let $S'$ and $S$ be lists of labels such that every label of $S'$ is also in $S$, and let $K$ be a key list, $\mathrm{op}$ a check, $a$ a label and $i$ an identifier. If the token naming $a$ and $i$ is accepted by the configuration $(S',K)$, it is accepted by $(S,K)$. Narrowing the supported list, with everything else fixed, cannot enlarge what is accepted. Source: RFC 8725 section 3.1 (https://www.rfc-editor.org/rfc/rfc8725.html#section-3.1) (the caller specifies the supported set) and RFC 7515 section 5.2 (the choice of algorithms is an application decision).
-- source:
--   RFC 8725 section 3.1 (https://www.rfc-editor.org/rfc/rfc8725.html#section-3.1) and RFC 7515 section 5.2

import Mathlib
import Definitions.hex_9e.hex_c6.Def_JwsAlgKey

namespace JwsAlgKey

/-- Narrowing the supported list, with the key store and the check unchanged, cannot make the
verifier accept more tokens. -/
theorem accepts_mono_supported {Alg KeyId : Type} (supported supported' : List Alg)
    (keys : List (KeyRec Alg KeyId)) (op : Alg → KeyRec Alg KeyId → Prop)
    (alg : Alg) (kid : KeyId)
    (hsub : ∀ a, a ∈ supported' → a ∈ supported)
    (h : accepts ⟨supported', keys⟩ op alg kid) : accepts ⟨supported, keys⟩ op alg kid := by sorry

end JwsAlgKey
