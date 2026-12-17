-- Prove2me | Theorems.hex_65.hex_65.Thm_ChachaPolyCt_Inst_codeAt_wrote_offImage
-- name    : ChachaPolyCt.Inst.codeAt_wrote_offImage
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:50:18.999669+00:00
-- url     : https://prove2.me/theorems/6565d840-99a4-5ccf-8fbc-933a63756c30
-- title:
--   Writes off the image leave the executable's code in place
-- statement:
--   If `CodeAt m 0x1001000 scriptElfAt 0xe000`, `Wrote A m m'` (permissions and VM metadata unchanged everywhere, bytes unchanged outside `A`), and no address of `A` is in `InImage`, then `CodeAt m' 0x1001000 scriptElfAt 0xe000`.
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a fact about the executable's image, its static data and its environment; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls

open Arm64 ChachaPolyCt

theorem ChachaPolyCt.Inst.codeAt_wrote_offImage {A : BitVec 64 → Prop} {m m' : Memory}
    (hc : Arm64Ct.CodeAt m 0x1001000#64 scriptElfAt 0xe000) (w : Arm64Ct.Wrote A m m')
    (hA : ∀ x, A x → ¬ InImage x) : Arm64Ct.CodeAt m' 0x1001000#64 scriptElfAt 0xe000 := by sorry
