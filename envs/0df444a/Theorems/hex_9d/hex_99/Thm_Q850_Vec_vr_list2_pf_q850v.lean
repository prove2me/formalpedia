-- Prove2me | Theorems.hex_9d.hex_99.Thm_Q850_Vec_vr_list2_pf_q850v
-- name    : Q850.Vec.vr_list2_pf_q850v
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T21:38:50.748665+00:00
-- url     : https://prove2.me/theorems/9d995918-54d3-5267-9222-1d5698fd1866
-- title:
--   Q850.Vec.vr_list2_pf_q850v (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.DrvTok.cmd_sealv_v3`, `ChachaPolyCt.DrvTok.cmd_openv_v3` and `ChachaPolyCt.DrvTok.cmd_openvd_v3`, carved for this platform from the Lean development *Machine-code proofs of the driver commands sealv, openv and openvd (DrvTok.cmd_sealv_v3, cmd_openv_v3, cmd_openvd_v3) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (lockstep symbolic execution of the driver's do_vec code, its list parser, secret reads, EVP_AEAD vectored call, output writes and frees, on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestones ChachaPolyCt.DrvTok.cmd_sealv_v3, ChachaPolyCt.DrvTok.cmd_openv_v3 and ChachaPolyCt.DrvTok.cmd_openvd_v3 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q850.Vec`, with `open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New`):
--
--   ```lean
--   theorem vr_list2_pf_q850v (hz : VEnv k H E C env p s Y kind vs j) {j1 : Nat} {ads : List Nat}
--       {adl : BitVec 64} {W : Bool → State}
--       (hW : VL H E C env p s Y kind vs 0x10030e8#64 j1 ads [] adl 0#64 W)
--       (hl1 : list ((tokStr p).drop j) = some (ads, (tokStr p).drop j1))
--       (h : ∀ j2 ios iol V, VL H E C env p s Y kind vs 0x10030fc#64 j2 ads ios adl iol V →
--         list ((tokStr p).drop j1) = some (ios, (tokStr p).drop j2) →
--         TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s)) :
--       TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s)
--   ```
--
--   **Definitions.** The statement is written with `Q810D.TokGoalX`, `Q850.Vec.VEnv` and `Q850.Vec.VL` (definitions bundle `Q850V000` of this split).
--
--   **Used by.** The proof of `Q850.Vec.vec_rest_q850v` of this split imports it.
-- source:
--   the submitter, written with Claude (lockstep symbolic execution of the driver's do_vec code, its list parser, secret reads, EVP_AEAD vectored call, output writes and frees, on the arm64-semantics v0.80.0 model), Machine-code proofs of the driver commands sealv, openv and openvd (DrvTok.cmd_sealv_v3, cmd_openv_v3, cmd_openvd_v3) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; after the milestones ChachaPolyCt.DrvTok.cmd_sealv_v3, ChachaPolyCt.DrvTok.cmd_openv_v3 and ChachaPolyCt.DrvTok.cmd_openvd_v3 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Definitions.hex_2c.hex_e3.Def_ChachaPolyCt_Driver
import Definitions.hex_ce.hex_30.Def_ChachaPolyCt_DrvTok
import Definitions.hex_30.hex_68.Def_ChachaPolyCt_DrvTok_v2
import Definitions.hex_11.hex_1a.Def_ChachaPolyCt_Heap_v2
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_44.hex_4c.Def_ChachaPolyCt_Sys
import Definitions.hex_9b.hex_fb.Def_ChachaPolyCt_Sys_v2
import Definitions.hex_54.hex_0b.Def_Q850V000

section

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem vr_list2_pf_q850v (hz : VEnv k H E C env p s Y kind vs j) {j1 : Nat} {ads : List Nat}
    {adl : BitVec 64} {W : Bool → State}
    (hW : VL H E C env p s Y kind vs 0x10030e8#64 j1 ads [] adl 0#64 W)
    (hl1 : list ((tokStr p).drop j) = some (ads, (tokStr p).drop j1))
    (h : ∀ j2 ios iol V, VL H E C env p s Y kind vs 0x10030fc#64 j2 ads ios adl iol V →
      list ((tokStr p).drop j1) = some (ios, (tokStr p).drop j2) →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  sorry

end Q850.Vec
end
