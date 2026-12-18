-- Prove2me | Theorems.hex_84.hex_24.Thm_AdvFaultPCP_claim_6_4
-- name    : AdvFaultPCP.claim_6_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:48:43.804495+00:00
-- url     : https://prove2.me/theorems/842486f7-2686-5589-af90-5f20d15039c8
-- title:
--   Claim 6.4: completeness — if R(x) = 0 for some x, the CSP built from the fault-detecting gadget is satisfiable (corrected: detector constraints only at timesteps with |E_det,t| ≥ λ_det)
-- statement:
--   Let $\mathcal R$ be a circuit over a finite gate set over $\mathbb F_2$ and $\bar{\mathcal R}$ a circuit over $\mathcal G'$ such that an input of $\mathcal R$ with output 0 yields an input of $\bar{\mathcal R}$ with all-0 output (Claim 6.3). Let $\mathcal R'$ be a circuit over $\mathcal G'$ on $\mathbb F_2$ with input and output codeword-dit labels, detector sets $E_{det,t'}$, $\lambda_{det}>0$, and decorated codes $D_{in},D_{out}$ with $\mathrm{Enc}_{out}(0)=0$, such that Item 1 of Definition 2.18 holds for $(\mathcal R',D_{in},D_{out},\bigsqcup_{t'}2^{E_{det,t'}}|_{\ge\lambda_{det}})$ and $\{\bar{\mathcal R}(\cdot)\}$. If some input $x$ has $\mathcal R(x)=0$, the CSP $\mathcal P(\mathcal R',E_{det})$ (fault, detector and output constraints over the transcript variables of $\mathcal R'$) is satisfiable.
--
--   Differences from the source:
--   - reading: claim inside a proof, about the objects constructed there → stated for all objects with the properties the proof has established before the claim (as hypotheses); reason: a claim inside a proof is about those objects; this contains the paper's claim for them
--   - reading: R′ the gadget given by Theorem 5.1 Item 1 for R̄ (r = 2, ε′ = ε/16) → any R′ with Item 1 of Definition 2.18 for {R̄(·)} and a linear output code (Enc_out(0) = 0); reason: the two properties the proof uses (p. 70)
--   - correction: P: a detector constraint y_{(j′,t′)} for every t′ ∈ [T′] and every j′ ∈ E_{det,t′} → detector constraints only at timesteps with |E_{det,t′}| ≥ λ_det; reason: at a timestep with |E_{det,t′}| < λ_det the family 2^{E_{det,t′}}|≥λ_det is empty, so Definition 2.18 gives no information on those dits and the proof's step "the transcript has value 0 on every detector set" fails; counterexample in DISPROOF.md (a detector dit set to 1 by Init and X^1, singleton detector set, λ_det = 2); soundness (Claim 6.5) never uses such constraints
--   - encoding: circuit R = (R_1, ..., R_T) with layer maps F_q^{N_{t-1}} -> F_q^{N_t} and faults F_t : F_q^{N_t} -> F_q^{N_t} → Circuit with active sets act t and layer maps on full states, always masked to the active set; faults likewise; supports as pairs (dit, timestep); reason: every map between the active-dit spaces arises and only the induced map is used; no instance changes
--   - encoding: codeword dits of D_in, D_out labelled by the input and output dits N_in, N_out → label maps ein, eout, required (IOLabels) to be bijections onto act 0 and act T; reason: the labelling is the identification the paper fixes; no instance changes
--   - reading: Definition 2.18 Item 1: for every x and every E in E_det, R(Enc_in x) in Enc_out(O(x)) and E is disjoint from supp tran → for every x, R(Enc_in x) in Enc_out(O(x)); and for every E in E_det, E disjoint from supp tran; reason: with E_det empty the printed quantifier order would drop the correctness requirement, contradicting Fact 2.19 (fault-tolerant = fault-detecting with E_det empty)
-- source:
--   A. Anshu, N. P. Breuckmann, L. Golowich, Q. T. Nguyen, U. Vazirani, Classical Adversarial Fault-Tolerance and PCPs, arXiv:2608.16860v1, Claim 6.4 (proof of Theorem 6.2), p. 70

import Definitions.hex_d6.hex_37.Def_AdvFaultPCP_Circuits
import Definitions.hex_7a.hex_2a.Def_AdvFaultPCP_Gadgets
import Definitions.hex_58.hex_af.Def_AdvFaultPCP_Syntax

set_option autoImplicit false

namespace AdvFaultPCP

/-- Claim 6.4 (completeness; proof of Theorem 6.2, arXiv:2608.16860v1, p. 70), stated over the
objects of the proof. `R` is a circuit over the gate set `gate` (identity gates allowed), and `R̄`
is a circuit over `{Init, Term, X^*, CX^*, CCX^*}` on `F_2` such that an input of `R` with output
`0` yields an input of `R̄` with all-`0` output (Claim 6.3). `R'` is a circuit description over
`{Init, Term, X^*, CX^*, CCX^*}` on `F_2` with input and output codeword dits labelled by `ein`,
`eout`, detector sets `E_{det,t}`, `λ_det > 0`, and decorated codes `D_in`, `D_out` whose output
encoding is linear on the zero message (`Enc_out(0) = 0`), such that Item 1 of Definition 2.18
holds for `(R', D_in, D_out, ⊔_t 2^{E_{det,t}}|_{≥λ_det})` and `{R̄(·)}`. If some input `x` has
`R(x) = 0`, then the CSP `P(R', E_det)` of the proof (fault, detector and output constraints over
the transcript variables of `R'`) is satisfiable. -/
theorem claim_6_4 (ι : Type) [Fintype ι] (gate : ι → Gate (ZMod 2)) (R : GCirc (Option ι))
    (Rb : GCirc (StdLabel (ZMod 2))) (hRb : Rb.WF StdLabel.gate)
    (h63 : (∃ x, (R.toCircuit (optGate gate)).OutputsConst x 0) →
      ∃ z, (Rb.toCircuit (StdLabel.gate (F := ZMod 2))).OutputsConst z 0)
    (R' : GCirc (StdLabel (ZMod 2))) (hR' : R'.WF StdLabel.gate) {nin nout : ℕ}
    (ein : Fin nin → ℕ) (eout : Fin nout → ℕ)
    (Din : DCode (ZMod 2) (Fin nin) (↥((Rb.toCircuit (StdLabel.gate (F := ZMod 2))).act 0) → ZMod 2))
    (Dout : DCode (ZMod 2) (Fin nout)
      (↥((Rb.toCircuit (StdLabel.gate (F := ZMod 2))).act Rb.T) → ZMod 2))
    (hlin : Dout.enc 0 = 0) (det : ℕ → Finset ℕ) (lamDet : ℝ) (hlam : 0 < lamDet)
    (hio : (R'.toCircuit (StdLabel.gate (F := ZMod 2))).IOLabels ein eout)
    (h1 : FDCorrect (R'.toCircuit (StdLabel.gate (F := ZMod 2))) ein eout Din Dout
      (detFamily R'.T det lamDet)
      {(Rb.toCircuit (StdLabel.gate (F := ZMod 2))).evalFin
        ((Rb.toCircuit (StdLabel.gate (F := ZMod 2))).act 0)
        ((Rb.toCircuit (StdLabel.gate (F := ZMod 2))).act Rb.T)}) :
    (∃ x, (R.toCircuit (optGate gate)).OutputsConst x 0) →
      (cspOfGadget R' det lamDet).Satisfiable := by sorry

end AdvFaultPCP
