-- Prove2me | Theorems.hex_60.hex_af.Thm_RamanujanLostNotebook_PartI_entry_8_3_1
-- name    : RamanujanLostNotebook.PartI.entry_8_3_1
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T03:03:13.35098+00:00
-- url     : https://prove2.me/theorems/60af566b-4be4-4917-9f04-de112c1b0e4d
-- title:
--   A common limit for the primitive-root terminal modification
-- statement:
--   Here (a;q)_n=product_(k=0..n-1)(1-a*q^k), (a;q)_infinity=product_(k>=0)(1-a*q^k), and [t,k]_q=(q;q)_t/((q;q)_k*(q;q)_(t-k)) for integers 0<=k<=t, zero otherwise. The continuants have P_0=0,P_1=1,Q_0=Q_1=1, and T_N=(1+q^(N-1))*T_(N-1)-T_(N-2) for N>=2, for T=P,Q at a=0; at N>=2 the modified T_N(a) is T_N(0)+a*T_(N-1)(0). For |q|<1 and a primitive cube root w, the full sequence P_N(w)/Q_N(w) converges to -w*(q^2;q^3)_infinity/(q;q^3)_infinity, and its denominator is eventually nonzero. Differs from the printed source: the phrase cube root of unity is restricted to a primitive root (w^3=1, w!=1), as required by the proof identity 1+w+w^2=0. At w=1,q=0, the depth-N quotient cycles through 2,-1,1/2 rather than converging. This explicit correction is ours. The independent pre-compile audit confirms the nonprimitive counterexample (the same three-cycle, with starting order 1/2,2,-1) and the primitive-root repair: maximum regular-case residual 2.27e-90 at 90-digit precision, numerical evidence, not a proof.
--
--   **Discrepancy from the printed source.** Differs from the printed source: the phrase cube root of unity is restricted to a primitive root (w^3=1, w!=1), as required by the proof identity 1+w+w^2=0. At w=1,q=0, the depth-N quotient cycles through 2,-1,1/2 rather than converging. This explicit correction is ours. The independent pre-compile audit confirms the nonprimitive counterexample (the same three-cycle, with starting order 1/2,2,-1) and the primitive-root repair: maximum regular-case residual 2.27e-90 at 90-digit precision, numerical evidence, not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 8, Entry 8.3.1, p. 211, eq. (8.3.4).

import Mathlib
import Definitions.hex_59.hex_17.Def_RamanujanLostNotebook_PartI_ch08_ch08P
import Definitions.hex_4a.hex_4b.Def_RamanujanLostNotebook_PartI_ch08_ch08PQ0
import Definitions.hex_60.hex_1d.Def_RamanujanLostNotebook_PartI_ch08_ch08Q
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

namespace RamanujanLostNotebook.PartI
theorem entry_8_3_1 (q w : ℂ) (hq : ‖q‖ < 1) (hw : w ^ 3 = 1) (hw1 : w ≠ 1) :
    (∀ᶠ N : ℕ in Filter.atTop, ch08Q q w N ≠ 0) ∧
    Filter.Tendsto (fun N : ℕ => ch08P q w N / ch08Q q w N)
      Filter.atTop (nhds (-w * qPochInf (q ^ 2) (q ^ 3) / qPochInf q (q ^ 3))) := by sorry
end RamanujanLostNotebook.PartI
