-- Prove2me | Theorems.hex_a1.hex_0f.Thm_Q794N_setup512_q809l
-- name    : Q794N.setup512_q809l
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:40:39.281605+00:00
-- url     : https://prove2.me/theorems/a10fa1ad-ec11-5299-aa96-0ad5c049aa10
-- title:
--   Q794N.setup512_q809l (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.exists_polyOk` and `ChachaPolyCt.chachaOk`, carved for this platform from the Lean development *Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q794N`, with `open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN`):
--
--   ```lean
--   theorem setup512_q809l (X : Cx E F lo out inp n) (raN : RaOutN E) (key nce : BitVec 64) (ctr : BitVec 32)
--       (himg : ∀ b, ImageLoaded (E b))
--       (h512 : 512 ≤ n) (nw : ctr.toNat + (n + 63) / 64 ≤ 2 ^ 32)
--       (hct : ∀ b, (E b).mem.read32 nce = ctr)
--       (kb : key.toNat + 32 ≤ 2 ^ 64) (nb : nce.toNat + 16 ≤ 2 ^ 64)
--       (krd : ∀ b a, InBuf (key, 32) a → IsReadable (E b).mem a)
--       (nrd : ∀ b a, InBuf (nce, 16) a → IsReadable (E b).mem a)
--       (kns : ∀ a, InBuf (key, 32) a → ¬ stackBelow lo (F + 160#64) a)
--       (nns : ∀ a, InBuf (nce, 16) a → ¬ stackBelow lo (F + 160#64) a)
--       (hlo : lo.toNat + 128 ≤ F.toNat)
--       (V : Bool → Vw) (hV : ∀ b, PS (E b) F lo out inp n key nce (V b))
--       (cont : ∀ W : Bool → Vw, (∀ b, O5 (E b) F lo out inp n (readBytes (E b).mem key 32)
--         (readBytes (E b).mem (nce + 4#64) 12) (readBytes (E b).mem inp n) ctr 0 (W b)) →
--         Reach k E (fun b => mk (E b) (W b) 0x1009a9c#64) Q) :
--       Reach k E (fun b => mk (E b) (V b) 0x1009a44#64) Q
--   ```
--
--   **Definitions.** The statement is written with `Q772.Reach`, `Q794N.O5`, `Q794N.PS`, `Q794N.RaOutN`, `Q772.Poly.Vw`, `Q772.Poly.mk` and `Q783.ChN.Cx` (definitions bundle `Q809L000` of this split).
--
--   **Used by.** The proof of `Q794N.path512_q809l` of this split imports it.
-- source:
--   the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model), Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; after the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439
import Definitions.hex_ca.hex_f1.Def_Q809L000

section

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {Q : (Bool → State) → Prop}

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

set_option maxHeartbeats 8000000 in
theorem setup512_q809l (X : Cx E F lo out inp n) (raN : RaOutN E) (key nce : BitVec 64) (ctr : BitVec 32)
    (himg : ∀ b, ImageLoaded (E b))
    (h512 : 512 ≤ n) (nw : ctr.toNat + (n + 63) / 64 ≤ 2 ^ 32)
    (hct : ∀ b, (E b).mem.read32 nce = ctr)
    (kb : key.toNat + 32 ≤ 2 ^ 64) (nb : nce.toNat + 16 ≤ 2 ^ 64)
    (krd : ∀ b a, InBuf (key, 32) a → IsReadable (E b).mem a)
    (nrd : ∀ b a, InBuf (nce, 16) a → IsReadable (E b).mem a)
    (kns : ∀ a, InBuf (key, 32) a → ¬ stackBelow lo (F + 160#64) a)
    (nns : ∀ a, InBuf (nce, 16) a → ¬ stackBelow lo (F + 160#64) a)
    (hlo : lo.toNat + 128 ≤ F.toNat)
    (V : Bool → Vw) (hV : ∀ b, PS (E b) F lo out inp n key nce (V b))
    (cont : ∀ W : Bool → Vw, (∀ b, O5 (E b) F lo out inp n (readBytes (E b).mem key 32)
      (readBytes (E b).mem (nce + 4#64) 12) (readBytes (E b).mem inp n) ctr 0 (W b)) →
      Reach k E (fun b => mk (E b) (W b) 0x1009a9c#64) Q) :
    Reach k E (fun b => mk (E b) (V b) 0x1009a44#64) Q := by
  sorry

end

end Q794N
end
