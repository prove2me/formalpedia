-- Prove2me | Theorems.hex_6d.hex_43.Thm_ChachaPolyCt_Inst_not_nstop_of_ra
-- name    : ChachaPolyCt.Inst.not_nstop_of_ra
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:47:57.762569+00:00
-- url     : https://prove2.me/theorems/6d433f6e-7da3-5b13-9db8-cc6fcfa810a7
-- title:
--   A running state past every return address has not left a nested call
-- statement:
--   For every `Outer`, states `t`, `u` and natural number `c`: if `u` is running, the return address of `t` is below `c` (`(t.regs.read 30).toNat < c`), `c ≤ u.pc.toNat`, `u.sp ≤ t.sp` (as natural numbers) and `¬ Outer u.pc`, then `¬ NStop Outer t u`.
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about lockstep execution, nesting and low equivalence; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

open Arm64 Arm64Ct

theorem ChachaPolyCt.Inst.not_nstop_of_ra {Outer : BitVec 64 → Prop} {t u : State} {c : Nat}
    (hrun : u.status = .Running) (hra : (t.regs.read 30).toNat < c) (hpc : c ≤ u.pc.toNat)
    (hsp : u.sp.toNat ≤ t.sp.toNat) (hm : ¬ Outer u.pc) : ¬ Arm64Ct.NStop Outer t u := by sorry
