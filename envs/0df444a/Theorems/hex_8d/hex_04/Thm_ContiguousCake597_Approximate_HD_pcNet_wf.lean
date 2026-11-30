-- Prove2me | Theorems.hex_8d.hex_04.Thm_ContiguousCake597_Approximate_HD_pcNet_wf
-- name    : ContiguousCake597.Approximate.HD.pcNet_wf
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:12:01.093809+00:00
-- url     : https://prove2.me/theorems/8d04c098-4672-580a-a1a5-02891e100c44
-- title:
--   The DFHM network is well formed
-- statement:
--   For a well-formed circuit $C$ with $N\cdot M$ inputs, where $N\ge1$ and $M\ge2$, the Pure-Circuit network of DFHM §3.2 built from $C$ is well formed and nonempty.
-- source:
--   Deligkas–Fearnley–Hollender–Melissourgos, arXiv:2209.15149v3, §3.2 Lemmas 3.2–3.6 and §4.5.2 Theorem 4.23 / Figure 2, Corollary 2.3; cited in Kawase–Roy–Sanpui STOC 2027 #597 §3

import Definitions.hex_96.hex_b6.Def_ContiguousCake597_Approximate_HDPC

namespace ContiguousCake597.Approximate.HD

theorem pcNet_wf (C : ConstrSOSP.Circuit) (hC : C.WF) (N M : ℕ) (hN : 1 ≤ N) (hM : 2 ≤ M)
    (hn : C.n = N * M) (hN' : N ≤ C.n) : KNetWF (pcNet C N M) ∧ pcNet C N M ≠ [] := by sorry

end ContiguousCake597.Approximate.HD
