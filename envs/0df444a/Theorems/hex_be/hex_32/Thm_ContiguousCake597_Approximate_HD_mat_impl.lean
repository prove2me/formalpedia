-- Prove2me | Theorems.hex_be.hex_32.Thm_ContiguousCake597_Approximate_HD_mat_impl
-- name    : ContiguousCake597.Approximate.HD.mat_impl
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:25:47.464054+00:00
-- url     : https://prove2.me/theorems/be322b13-1df5-5ffa-a623-df40f9bda44f
-- title:
--   Polynomial-time threshold instance from the labelling circuit
-- statement:
--   There is a polynomial-time map that sends the code of a circuit $C_1$ (followed by anything) to the binary code of the $0/1$ adjacency matrix of the threshold graph compiled from the DFHM network of $C_1$, with $N=\lfloor C_1.n/8\rfloor$ and $M=8$.
-- source:
--   Glue of the reduction End-of-Line ≤ threshold games (DFHM arXiv:2209.15149 §3.2, Theorem 4.23), cited in Kawase–Roy–Sanpui STOC 2027 #597 §3

import Definitions.hex_78.hex_ac.Def_ContiguousCake597_Approximate_HDGlue

namespace ContiguousCake597.Approximate.HD

theorem mat_impl : ∃ fM : List Bool → List Bool, CookPvsNP.PolyTimeComputable fM ∧
    ∀ C1 C2 : ConstrSOSP.Circuit,
      fM (ConstrSOSP.encCircuit C1 ++ ConstrSOSP.encCircuit C2) =
        CardinalMatching.encRatMatrix (kcompile (pcNet C1 (C1.n / 8) 8)).n
          (thrMat (kcompile (pcNet C1 (C1.n / 8) 8))) := by sorry

end ContiguousCake597.Approximate.HD
