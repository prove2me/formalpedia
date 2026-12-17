-- Prove2me | Theorems.hex_9e.hex_97.Thm_ChachaPolyCt_Inst_imageLoaded_wrote_offImage
-- name    : ChachaPolyCt.Inst.imageLoaded_wrote_offImage
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:49:59.181057+00:00
-- url     : https://prove2.me/theorems/9e972b21-917f-5198-b38c-cdc6e23fc7d8
-- title:
--   Writes off the image keep it loaded
-- statement:
--   If `ImageLoaded s`, `Wrote A s.mem s'.mem`, and no address of `A` is in `InImage`, then `ImageLoaded s'`.
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a fact about the executable's image, its static data and its environment; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls

open Arm64 ChachaPolyCt

theorem ChachaPolyCt.Inst.imageLoaded_wrote_offImage {A : BitVec 64 → Prop} {s s' : State} (h : ImageLoaded s)
    (w : Arm64Ct.Wrote A s.mem s'.mem) (hA : ∀ x, A x → ¬ InImage x) : ImageLoaded s' := by sorry
