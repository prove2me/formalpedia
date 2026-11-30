-- Prove2me | Theorems.hex_9e.hex_c5.Thm_NetworkEquilibriumCLS_LinearNash_FGHS25_LC_tl_poly_wf
-- name    : NetworkEquilibriumCLS.LinearNash.FGHS25.LC.tl_poly_wf
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:26:11.728178+00:00
-- url     : https://prove2.me/theorems/9ec5fcd0-0d5c-5550-a13b-eec81ba507bc
-- title:
--   The robust mesa circuit is polynomial-time constructible
-- statement:
--   **Statement (polynomial-time constructibility).** There are polynomial-time computable maps $F_G,F_\delta$ on bit strings with the following property. For all $n,m\in\mathbb N$, rationals $\Gamma,\delta'$, every well-formed Boolean circuit $B$ with $2n\le B.n$ and $5m\le B.n$, and every bit string $r$, on input
--   $$\langle n\rangle\,\langle m\rangle\,\langle\Gamma\rangle\,\langle\delta'\rangle\,\langle B\rangle\,r$$
--   the map $F_G$ outputs the code of the gate list `tlBuild n m Γ B`, and $F_\delta$ outputs the code of the rational `tlDelta n m Γ δ'`.
--
--   This is the "computable in polynomial time" part of FGHS25 Lemma 5.1 for the explicit construction. The hypotheses $2n\le B.n$ and $5m\le B.n$ ensure that the input is at least as long as the number of gates is large.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Computing KKT Solutions of Quadratic Programs, J. ACM 72(5):31 (2025), arXiv:2311.13738, Lemma 5.1 (p.32), construction in Sections 5.1-5.3 (p.34-44). Sub-lemma of the formalized proof of Lemma 5.1 (own decomposition of the construction).

import Mathlib
import Definitions.hex_e7.hex_76.Def_NetworkEquilibriumCLS_LinearNash_FGHS25TL
import Definitions.hex_4e.hex_d1.Def_ConstrSOSP_Circuit_WF
import Definitions.hex_31.hex_f2.Def_ConstrSOSP_encCircuit
import Definitions.hex_9f.hex_7e.Def_NetworkEquilibriumCLS_LinearNash_FGHS25Mesa
import Definitions.hex_7d.hex_c9.Def_NetworkEquilibriumCLS_LinearNash_Quadratics

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.FGHS25.TLB

namespace NetworkEquilibriumCLS.LinearNash.FGHS25.LC

theorem tl_poly_wf : ∃ FG Fd : List Bool → List Bool, PolyTime FG ∧ PolyTime Fd ∧
    ∀ (n m : ℕ) (Γ δ' : ℚ) (B : ConstrSOSP.Circuit) (rest : List Bool),
      B.WF → 2 * n ≤ B.n → 5 * m ≤ B.n →
      FG (encNat n ++ encNat m ++ encRat Γ ++ encRat δ' ++ ConstrSOSP.encCircuit B ++ rest) =
        encList tlGateCode (tlBuild n m Γ B) ∧
      Fd (encNat n ++ encNat m ++ encRat Γ ++ encRat δ' ++ ConstrSOSP.encCircuit B ++ rest) =
        encRat (tlDelta n m Γ δ') := by sorry

end NetworkEquilibriumCLS.LinearNash.FGHS25.LC
