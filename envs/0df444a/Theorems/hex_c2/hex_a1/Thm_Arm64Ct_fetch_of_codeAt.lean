-- Prove2me | Theorems.hex_c2.hex_a1.Thm_Arm64Ct_fetch_of_codeAt
-- name    : Arm64Ct.fetch_of_codeAt
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:33:20.392834+00:00
-- url     : https://prove2.me/theorems/c2a1cd32-4494-52ea-97ab-e61d117438b7
-- title:
--   An instruction fetch from code in memory decodes the code word
-- statement:
--   If `CodeAt m base code len`, the base is 4-byte aligned, the code does not wrap around the address space (`base.toNat + len ≤ 2^64`), and `a = base + o` for an offset `o` that is a multiple of 4 with `o + 4 ≤ len`, then for every program `prog`, `prog.fetchMem m a = decode (codeWord code o)`: the instruction fetched at `a` is the decoding of the little-endian word at offset `o`.
--
--   Part of a library of lemmas over bundle `Arm64v080Ct_Lib` and bundle `Arm64v080Ct_Contract`, for proofs of relational constant-time contracts on the AArch64 semantics (namespace `Arm64Ct`).
-- source:
--   the relational constant-time contracts of bundle Def_Arm64v080Ct_Contract (CtRun, CtCallOut, RunTo, ctTraceEquiv, LowEq), on Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about code in memory and lockstep execution; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

open Arm64 Arm64Ct

theorem Arm64Ct.fetch_of_codeAt (prog : Program) {m : Memory} {base : BitVec 64} {code : Nat → BitVec 8}
    {len : Nat} (hc : CodeAt m base code len) (a : BitVec 64) (o : Nat)
    (ha : a = base + BitVec.ofNat 64 o) (ho : o + 4 ≤ len) (h4 : o % 4 = 0)
    (hal : base.toNat % 4 = 0) (hlen : base.toNat + len ≤ 2 ^ 64) :
    prog.fetchMem m a = decode (codeWord code o) := by
  sorry
