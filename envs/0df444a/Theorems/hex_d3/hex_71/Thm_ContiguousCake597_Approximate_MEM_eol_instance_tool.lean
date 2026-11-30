-- Prove2me | Theorems.hex_d3.hex_71.Thm_ContiguousCake597_Approximate_MEM_eol_instance_tool
-- name    : ContiguousCake597.Approximate.MEM.eol_instance_tool
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:21:10.981679+00:00
-- url     : https://prove2.me/theorems/d37171a1-8a1d-4f46-832e-54665335dceb
-- title:
--   Compiling poly-time successor/predecessor maps into End-of-Line circuits
-- statement:
--   Let $h_S,h_P$ be polynomial-time maps that send an instance string $s$ and an $n_b(s)$-bit string $x$ to an $n_b(s)$-bit string. Here $n_b(s)\ge1$ and $s\mapsto 1^{n_b(s)}$ is polynomial-time computable.
--
--   Then there is a polynomial-time map $F$ that sends each $s$ to the code of two well-formed Boolean circuits $C_S,C_P$ on $n_b(s)$ inputs computing $x\mapsto h_S(s,x)$ and $x\mapsto h_P(s,x)$ on all inputs of that length.
--
--   This is the standard tableau compilation of a polynomial-time Turing machine into a polynomial-size circuit. It turns a succinctly described successor/predecessor graph into an End-of-Line instance.
-- source:
--   Kawase–Roy–Sanpui, STOC 2027 #597, §2 (PPAD membership of Contiguous-EF, cited); construction after Deng–Qi–Saberi 2012 §3 and Su 1999

import Definitions.hex_10.hex_5e.Def_ContiguousCake597_Approximate_MEMDefs

namespace ContiguousCake597.Approximate.MEM

theorem eol_instance_tool (hS hP : List (Option (Bool ⊕ Bool)) → List Bool)
    (hSp : CookPvsNP.PolyTimeComputable hS) (hPp : CookPvsNP.PolyTimeComputable hP)
    (nb : List Bool → ℕ) (hnb : CookPvsNP.PolyTimeComputable (fun s => List.replicate (nb s) true))
    (hpos : ∀ s, 1 ≤ nb s)
    (hlenS : ∀ s x, x.length = nb s → (hS (pairEnc s x)).length = nb s)
    (hlenP : ∀ s x, x.length = nb s → (hP (pairEnc s x)).length = nb s) :
    ∃ F : List Bool → List Bool, CookPvsNP.PolyTimeComputable F ∧
      ∀ s, ∃ CS CP : ConstrSOSP.Circuit,
        F s = ConstrSOSP.encCircuit CS ++ ConstrSOSP.encCircuit CP ∧
        CS.WF ∧ CP.WF ∧ CS.n = nb s ∧ CP.n = nb s ∧
        ∀ x, x.length = nb s → CS.eval x = hS (pairEnc s x) ∧ CP.eval x = hP (pairEnc s x) := by
  sorry

end ContiguousCake597.Approximate.MEM
