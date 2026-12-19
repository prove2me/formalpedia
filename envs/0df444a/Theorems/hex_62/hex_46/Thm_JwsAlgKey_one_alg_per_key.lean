-- Prove2me | Theorems.hex_62.hex_46.Thm_JwsAlgKey_one_alg_per_key
-- name    : JwsAlgKey.one_alg_per_key
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-19T02:36:41.648018+00:00
-- url     : https://prove2.me/theorems/6246da52-c08b-57cf-aeeb-d497c905a8c0
-- title:
--   In a well-formed key store one identifier is accepted with at most one algorithm
-- statement:
--   For every well-formed configuration, every check, labels $a,a'$ and identifier $i$: if the token naming $a$ and $i$ is accepted and the token naming $a'$ and $i$ is accepted, then $a=a'$. So a key identifier is accepted with at most one algorithm, whatever the check is, even if it holds for every algorithm. This is the property that blocks the attack of RFC 8725 section 2.1, in which the algorithm of a token is changed from RS256 to HS256 so that the RSA public key is used as an HMAC secret. Source: RFC 8725 section 3.1 (https://www.rfc-editor.org/rfc/rfc8725.html#section-3.1), and RFC 8725 section 2.1.
-- source:
--   RFC 8725 section 3.1 (https://www.rfc-editor.org/rfc/rfc8725.html#section-3.1) and section 2.1

import Mathlib
import Definitions.hex_9e.hex_c6.Def_JwsAlgKey

namespace JwsAlgKey

/-- If records with the same identifier are bound to the same algorithm, then one key identifier is
accepted with at most one algorithm, whatever the check `op` is. -/
theorem one_alg_per_key {Alg KeyId : Type} (cfg : Config Alg KeyId) (hwf : KeysWF cfg)
    (op : Alg → KeyRec Alg KeyId → Prop) (alg alg' : Alg) (kid : KeyId)
    (h : accepts cfg op alg kid) (h' : accepts cfg op alg' kid) : alg = alg' := by sorry

end JwsAlgKey
