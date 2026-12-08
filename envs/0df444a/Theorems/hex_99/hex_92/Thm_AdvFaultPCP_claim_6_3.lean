-- Prove2me | Theorems.hex_99.hex_92.Thm_AdvFaultPCP_claim_6_3
-- name    : AdvFaultPCP.claim_6_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:47:55.411927+00:00
-- url     : https://prove2.me/theorems/99927456-319b-51a9-9291-ad215bb6f099
-- title:
--   Claim 6.3: circuit-SAT reduces to all-zero-output satisfiability of a constant-depth linear-size circuit over {Init, Term, X^*, CX^*, CCX^*} (corrected: polynomial in the encoding length)
-- statement:
--   Fix a finite set of gates over $\mathbb F_2$. There are constants $c_1,c_2,C>0$ and a polynomial-time algorithm mapping every circuit $\mathcal R$ over the gate set with a single output dit, of size $s$, to a circuit $\bar{\mathcal R}$ using space $|\bar N|=\Theta(s)$ ($c_1s\le|\bar N|\le c_2s$), time $\bar T=O(1)$ ($\le C$) and gate set $\mathcal G'=\{\mathrm{Init},\mathrm{Term},X^*,CX^*,CCX^*\}$, such that $\bar{\mathcal R}$ has an input yielding the all-0 output iff $\mathcal R$ has an input yielding output 0.
--
--   Differences from the source:
--   - correction: "R̄ can be constructed from R in poly(s) time" → Turing.TM2ComputableInPolyTime from the encoding of R (time polynomial in its length); reason: boundary: R may contain many identity gates, which do not count in s, so its description can be much longer than s and cannot be read in poly(s) time; this is the sense of "polynomial-time algorithm" in Theorem 6.2
--   - reading: Θ(s), O(1) → explicit constants c₁, c₂, C depending only on the gate set (fixed before them); reason: the paper fixes the gate set first
--   - encoding: a set G of gates each acting on O(1) bits; identity gates → gate : ι → Gate F₂ with ι finite; circuits described with labels Option ι, none the identity gate; reason: a set of gates of bounded arity over F₂ is finite; identity gates are always allowed and not counted in the size
--   - encoding: circuits → gate-level descriptions (GCirc) over dits in ℕ, well formed; reason: an algorithm takes a description; every circuit using a gate set has one
--   - encoding: circuit R = (R_1, ..., R_T) with layer maps F_q^{N_{t-1}} -> F_q^{N_t} and faults F_t : F_q^{N_t} -> F_q^{N_t} → Circuit with active sets act t and layer maps on full states, always masked to the active set; faults likewise; supports as pairs (dit, timestep); reason: every map between the active-dit spaces arises and only the induced map is used; no instance changes
-- source:
--   A. Anshu, N. P. Breuckmann, L. Golowich, Q. T. Nguyen, U. Vazirani, Classical Adversarial Fault-Tolerance and PCPs, arXiv:2608.16860v1, Claim 6.3 (proof of Theorem 6.2), p. 67

import Definitions.hex_d6.hex_37.Def_AdvFaultPCP_Circuits
import Definitions.hex_58.hex_af.Def_AdvFaultPCP_Syntax

set_option autoImplicit false

namespace AdvFaultPCP

/-- Claim 6.3 (proof of Theorem 6.2; arXiv:2608.16860v1, pp. 67-68). Fix a finite set of gates
`gate : ι → Gate F_2` (identity gates, label `none`, are always allowed). There are constants
`c₁, c₂, C > 0` (depending only on the gate set) and a polynomial-time algorithm that maps every
circuit `R` using the gate set with a single output dit, of size `s`, to a circuit `R̄` using
space `|N̄| = Θ(s)` (`c₁ s ≤ |N̄| ≤ c₂ s`), time `T̄ = O(1)` (`T̄ ≤ C`) and gate set
`G' = {Init, Term, X^*, CX^*, CCX^*}` over `F_2`, such that `R̄` has an input yielding the
all-`0` output iff `R` has an input yielding output `0`. "Polynomial time" is polynomial in the
length of the encoding of `R`. -/
theorem claim_6_3 (ι : Type) [Fintype ι] (gate : ι → Gate (ZMod 2)) :
    ∃ (c1 c2 Cb : ℝ), 0 < c1 ∧ 0 < c2 ∧ 0 < Cb ∧
    ∃ f : GCirc (Option ι) → GCirc (StdLabel (ZMod 2)),
      Nonempty (Turing.TM2ComputableInPolyTime (encGCirc (finCode (Option ι)))
        (encGCirc StdLabel.code) f) ∧
      ∀ R : GCirc (Option ι), R.WF (optGate gate) →
        ((R.toCircuit (optGate gate)).act R.T).card = 1 →
        (f R).WF StdLabel.gate ∧
        c1 * (R.size (optGate gate) : ℝ) ≤ ((f R).toCircuit (StdLabel.gate (F := ZMod 2))).spaceSet.card ∧
        (((f R).toCircuit (StdLabel.gate (F := ZMod 2))).spaceSet.card : ℝ) ≤
          c2 * (R.size (optGate gate) : ℝ) ∧
        ((f R).T : ℝ) ≤ Cb ∧
        ((∃ z, ((f R).toCircuit (StdLabel.gate (F := ZMod 2))).OutputsConst z 0) ↔
          ∃ x, (R.toCircuit (optGate gate)).OutputsConst x 0) := by sorry

end AdvFaultPCP
