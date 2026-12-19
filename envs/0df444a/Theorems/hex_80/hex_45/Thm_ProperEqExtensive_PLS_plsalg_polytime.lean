-- Prove2me | Theorems.hex_80.hex_45.Thm_ProperEqExtensive_PLS_plsalg_polytime
-- name    : ProperEqExtensive.PLS.plsalg_polytime
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:32:44.058932+00:00
-- url     : https://prove2.me/theorems/8045073e-2d1c-55cf-a4bb-31cc503e50ec
-- title:
--   The plan-mixture local search is polynomial-time
-- statement:
--   The plan-mixture local search of Theorem 5.7(3) runs in polynomial time.
--
--   Let $S$, $V$ be the successor and value maps of the local search (definition `ProperEqExtensive_PLSAlg`) on inputs $\langle c,v\rangle$ (game code $c$, vertex $v$). Let $N(c)$ be the number of vertex bits, and let $A(c,y)$ be the answer decoder. Then:
--
--   1. $S$ and $V$ are computable in polynomial time;
--   2. $(c,y)\mapsto A(c,y)$ is computable in polynomial time;
--   3. for all polynomial-time maps $G_S,G_V$, the instance builder
--
--   $$
--   x\;\longmapsto\;\mathrm{enc}\big(N(x)\big)\,\Vert\,G_S\big(\langle x,1^{N(x)},1^{N(x)}\rangle\big)\,\Vert\,G_V\big(\langle x,1^{N(x)},1^{N(x)}\rangle\big)
--   $$
--
--   is computable in polynomial time.
--
--   Here $\mathrm{enc}$ is the binary code of a natural number and $\langle\cdot\rangle$ is the self-delimiting tuple code. Item 3 is applied with $G_S,G_V$ the uniform circuit generators for $S$ and $V$. Its output is then a LocalOpt instance $(N,S,V)$.
--
--   This is the complexity half of the $\mathsf{PLS}$ membership of exact normal-form proper equilibria in potential extensive-form games.
--
--   **Formalization Note** Polynomial time is `Turing.MultiTapeTM.ComputableInPolyTime` (Complexitylib multitape machines) with the identity bit encoding; pairs use `encPair`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Theorem 5.7(3), PDF pp. 17-18

import Mathlib
import Definitions.hex_08.hex_e2.Def_ProperEqExtensive_PLSAlg
import Definitions.hex_4c.hex_2a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_PolyTime
import Definitions.hex_e2.hex_c7.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_List
import Definitions.hex_39.hex_ac.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Pair

namespace ProperEqExtensive.PLS

open ProperEqExtensive.PLSA

theorem plsalg_polytime :
    Turing.MultiTapeTM.ComputableInPolyTime SF Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encBits ∧
    Turing.MultiTapeTM.ComputableInPolyTime VF Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encBits ∧
    Turing.MultiTapeTM.ComputableInPolyTime (fun p : List Bool × List Bool => ansF p.1 p.2)
      (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits ∧
    ∀ GS GV : List Bool → List Bool,
      Turing.MultiTapeTM.ComputableInPolyTime GS Turing.MultiTapeTM.encBits
        Turing.MultiTapeTM.encBits →
      Turing.MultiTapeTM.ComputableInPolyTime GV Turing.MultiTapeTM.encBits
        Turing.MultiTapeTM.encBits →
      Turing.MultiTapeTM.ComputableInPolyTime (fun x => ProperEqExtensive.encNat (NF x) ++
          GS (AMRangeAvoid.Characterization.tupleCode
            [x, List.replicate (NF x) true, List.replicate (NF x) true]) ++
          GV (AMRangeAvoid.Characterization.tupleCode
            [x, List.replicate (NF x) true, List.replicate (NF x) true]))
        Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits := by sorry

end ProperEqExtensive.PLS
