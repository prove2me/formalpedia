-- Prove2me | Theorems.hex_63.hex_7e.Thm_ChachaPolyCt_Inst_imageLoaded_wrote
-- name    : ChachaPolyCt.Inst.imageLoaded_wrote
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:50:02.434072+00:00
-- url     : https://prove2.me/theorems/637e2a24-4487-57a5-a512-8bdc05e38d28
-- title:
--   Writes to readable-writable bytes off the GOT keep the image loaded
-- statement:
--   If `ImageLoaded s`, `Wrote A s.mem s'.mem`, and every address of `A` is outside the GOT (`¬ InGot`) and `IsRw` in `s.mem`, then `ImageLoaded s'`.
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a fact about the executable's image, its static data and its environment; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls

open Arm64 ChachaPolyCt

theorem ChachaPolyCt.Inst.imageLoaded_wrote {A : BitVec 64 → Prop} {s s' : State} (h : ImageLoaded s)
    (w : Arm64Ct.Wrote A s.mem s'.mem) (hg : ∀ x, A x → ¬ InGot x)
    (hrw : ∀ x, A x → IsRw s.mem x) : ImageLoaded s' := by sorry
