-- Prove2me | Theorems.hex_cc.hex_80.Thm_DetANN_Thm11_outer_qry_spec_bounded_lit
-- name    : DetANN.Thm11.outer_qry_spec_bounded_lit
-- status  : Proved
-- author  : @milia
-- created : 2026-11-28T14:46:17.665984+00:00
-- url     : https://prove2.me/theorems/cc80a9d8-e057-564d-af50-1bd1b80309c1
-- title:
--   Theorem 1.1, outer query: time and local answers, with literal bounds on both inner programs
-- statement:
--   Let $\mathrm{Pre}_3,\mathrm{Qry}_3$ be deterministic programs that satisfy $\mathrm{InnerSpec}(\mathrm{Pre}_3,\mathrm{Qry}_3,C,K,C_p)$ (definition `DetANN_Thm11_Stored`, the guarantees of Lemma 3.3) with $C>1$, and let $C_b\ge C$ be an integer. Let $\mathrm{Qry}_3$ use only registers below $n_3$ (`UsesBelow`), and let **both** $\mathrm{Pre}_3$ and $\mathrm{Qry}_3$ have integer literals of absolute value at most $X_3\ge1$ (`LitBound`). Write $\mathrm{outerQry}$ for the query program of definition `DetANN_Thm11_OuterProg` with these parameters and a literal $c_0$.
--
--   Then there is $c_0^{\min}$ such that for every $c_0\ge c_0^{\min}$ there are constants $C_q,K_q$ with the following property. Take an instance with $n\ge2$, $1\le d\le n$, injective $P:[n]\to\mathbb R^d$ and $\varepsilon\in(0,1)$, together with $k$, a constant $C_0$ with $c_0\le C_0\le2c_0+1$, and a state $s$ satisfying $\mathrm{OuterStored}(\mathrm{Pre}_3,X_3,\mathrm{innerQT},P,\varepsilon,C_0,k,s)$. Then for every query $q\in\mathbb R^d$, $\mathrm{outerQry}$ started on the query layout of $q$ over $s$ halts after some $t'$ steps with work at most
--   $$C_q\big(d^2+d\,\varepsilon^{-K_q}(1+\log n)^{K_q}\big),$$
--   and its answer pointer $0$ holds an index $a$ with $\mathrm{LocalAnswer}(C_0,k,P,\varepsilon,q,a)$ (definition `DetANN_Thm11_Split`).
--
--   This is `outer_qry_spec_bounded` with the extra hypothesis $\mathrm{LitBound}(\mathrm{Pre}_3,X_3)$. Without it the statement is not provable: `OuterStored` only describes each inner window as the halted run of $\mathrm{Pre}_3$, and a literal of $\mathrm{Pre}_3$ larger than every window radius can be stored there and then used by $\mathrm{Qry}_3$ as an address outside all windows, where `OuterStored` says nothing. With the literal bound, the inner state is bounded by $(n+m+1+X_3)2^{t}$ (`bounded_run`), and the room condition of `OuterStored` keeps the inner query inside its window. The composition already has this bound (both inner programs come from `exists_litBound`).
-- source:
--   Original, written for the mission 'Deterministic Approximate Nearest Neighbors in High Dimensions' for the machine part of DetANN.theorem_1_1 (Feng, Indyk, STOC 2027 submission, Theorem 1.1, p.2; the construction of §7.4, p.19). The machine is PNormReg (definition PNormReg_Machine) with the conventions of DetANN_DataStructure.

import Mathlib
import Definitions.hex_5e.hex_d0.Def_PNormReg_Machine
import Definitions.hex_fe.hex_c4.Def_PNormRegLib_Reloc
import Definitions.hex_1e.hex_05.Def_PNormRegLib_AddressBound
import Definitions.hex_6d.hex_cd.Def_DetANN_DataStructure
import Definitions.hex_f3.hex_35.Def_DetANN_Construction
import Definitions.hex_77.hex_9c.Def_DetANN_TupleFamily
import Definitions.hex_ec.hex_3d.Def_DetANN_Thm11_Split
import Definitions.hex_91.hex_af.Def_DetANN_Thm11_OuterProg
import Definitions.hex_1d.hex_6f.Def_DetANN_Thm11_Stored

namespace DetANN

namespace Thm11

open PNormReg PNormRegLib

/-- **The outer query (Q″).** For an inner pair with the guarantees of Lemma 3.3 (register bound `n3`
of the inner query, literal bound `X3` of both inner programs, constants `C ≤ Cb`, `K`, `Cp`) there is a threshold `c0min` such that for every
literal `c0 ≥ c0min` there are constants `Cq, Kq` with: for every instance with `n ≥ 2`, every
padding `k`, every `C₀` with `c0 ≤ C₀ ≤ 2 c0 + 1` and every state `s` that is `OuterStored`, every query `q` is
answered by the outer query program within `Cq·(d² + d ε^{−Kq}(1 + log n)^{Kq})` steps, with a local
answer. -/
theorem outer_qry_spec_bounded_lit :
    ∀ (Pre₃ Qry₃ : Program), DetProgram Pre₃ → DetProgram Qry₃ →
      ∀ (n3 X3 : ℕ), UsesBelow Qry₃ n3 n3 → LitBound Qry₃ X3 → LitBound Pre₃ X3 → 1 ≤ X3 →
        ∀ (C : ℝ) (K Cp Cb : ℕ), 1 < C → C ≤ Cb → InnerSpec Pre₃ Qry₃ C K Cp →
          ∃ c0min : ℕ, ∀ c0 : ℕ, c0min ≤ c0 → ∃ Cq Kq : ℕ, ∀ d n : ℕ, 1 ≤ d → d ≤ n → 2 ≤ n →
            ∀ P : Fin n → EuclideanSpace ℝ (Fin d), Function.Injective P →
              ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ (k : ℕ) (C₀ : ℝ) (s : State), (c0 : ℝ) ≤ C₀ → C₀ ≤ 2 * c0 + 1 →
                OuterStored Pre₃ X3 (innerQT Cp C₀ k P ε) P ε C₀ k s →
                ∀ q : EuclideanSpace ℝ (Fin d), ∃ t' : ℕ,
                  (run (outerQry Qry₃ n3 c0 Cb K Cp X3) (queryState d s q) detTape t').halted = true ∧
                  ((run (outerQry Qry₃ n3 c0 Cb K Cp X3) (queryState d s q) detTape t').work : ℝ) ≤
                    (Cq : ℝ) * ((d : ℝ) ^ 2 + d * ε⁻¹ ^ Kq * (1 + Real.log n) ^ Kq) ∧
                  ∃ a : Fin n,
                    (run (outerQry Qry₃ n3 c0 Cb K Cp X3) (queryState d s q) detTape t').core.ptrs 0 =
                      (a : ℤ) ∧ LocalAnswer C₀ k P ε q a := by
  sorry

end Thm11

end DetANN
