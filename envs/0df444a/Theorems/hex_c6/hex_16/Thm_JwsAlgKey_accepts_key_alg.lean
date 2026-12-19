-- Prove2me | Theorems.hex_c6.hex_16.Thm_JwsAlgKey_accepts_key_alg
-- name    : JwsAlgKey.accepts_key_alg
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-19T02:34:56.019319+00:00
-- url     : https://prove2.me/theorems/c6164984-96f6-50ce-81fa-6e635200877f
-- title:
--   An accepted token names a key bound to exactly the header algorithm
-- statement:
--   For every configuration, check, label $a$ and identifier $i$: if the token naming $a$ and $i$ is accepted, then the key list contains a record with identifier $i$ that is bound to exactly $a$, and the check holds for $a$ and that record. So the algorithm of the header equals the algorithm the key is bound to, and the operation under that algorithm succeeded. Source: RFC 8725 section 3.1 (https://www.rfc-editor.org/rfc/rfc8725.html#section-3.1) (the header algorithm must be the one used; each key is used with exactly one algorithm, checked when the operation is performed).
-- source:
--   RFC 8725 section 3.1 (https://www.rfc-editor.org/rfc/rfc8725.html#section-3.1)

import Mathlib
import Definitions.hex_9e.hex_c6.Def_JwsAlgKey

namespace JwsAlgKey

/-- An accepted token names a key record that is bound to exactly the algorithm of the header,
and the check under that algorithm succeeds for that record. -/
theorem accepts_key_alg {Alg KeyId : Type} (cfg : Config Alg KeyId)
    (op : Alg → KeyRec Alg KeyId → Prop) (alg : Alg) (kid : KeyId)
    (h : accepts cfg op alg kid) :
    ∃ k ∈ cfg.keys, k.kid = kid ∧ k.alg = alg ∧ op alg k := by sorry

end JwsAlgKey
