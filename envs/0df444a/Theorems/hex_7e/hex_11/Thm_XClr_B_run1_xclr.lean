-- Prove2me | Theorems.hex_7e.hex_11.Thm_XClr_B_run1_xclr
-- name    : XClr.B.run1_xclr
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T16:50:24.554933+00:00
-- url     : https://prove2.me/theorems/7e11e962-9b96-5727-abd8-74925375f674
-- title:
--   XClr.B.run1_xclr: intermediate lemma of Machine-code disproof of secret clearing for XChaCha20-Poly1305 EVP_AEAD_CTX_seal in BoringSSL (AArch64, arm64-semantics v0.80.0), carved
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyClear.xchacha_seal_clears_key_false`, carved for this platform from the Lean development *Machine-code disproof of secret clearing for XChaCha20-Poly1305 EVP_AEAD_CTX_seal in BoringSSL (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (lockstep symbolic execution of two runs of the AArch64 code of BoringSSL's EVP_AEAD_CTX_seal on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the statement ChachaPolyClear.xchacha_seal_clears_key_false on prove2.me. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `XClr.B`, with `open Arm64 ChachaPolyCt Arm64Ct`, `open Conc`):
--
--   ```lean
--   theorem run1_xclr : run 78 (st k1) = Mst k1
--   ```
--
--   **Definitions.** The statement is written with `XClr.B.Mst`, `XClr.B.run`, `XClr.Conc.k1` and `XClr.Conc.st` (definitions bundle `XClr000` of this split).
--
--   **Used by.** The proof of `ChachaPolyClear.xchacha_seal_clears_key_false` of this split imports it.
-- source:
--   the submitter, written with Claude (lockstep symbolic execution of two runs of the AArch64 code of BoringSSL's EVP_AEAD_CTX_seal on the arm64-semantics v0.80.0 model), Machine-code disproof of secret clearing for XChaCha20-Poly1305 EVP_AEAD_CTX_seal in BoringSSL (AArch64, arm64-semantics v0.80.0), carved; after the statement ChachaPolyClear.xchacha_seal_clears_key_false on prove2.me

import Lean
import Definitions.hex_a3.hex_b7.Def_ChachaPolyClear_Call
import Definitions.hex_5d.hex_be.Def_ChachaPolyCt_ErrQ
import Definitions.hex_f9.hex_17.Def_ChachaPolyCt_Glue
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_d4.hex_0d.Def_XClr000

section

open Arm64 ChachaPolyCt Arm64Ct

set_option maxRecDepth 100000

namespace XClr.B

open Conc

set_option maxHeartbeats 4000000 in
theorem run1_xclr : run 78 (st k1) = Mst k1 := by
  sorry

end XClr.B
end
